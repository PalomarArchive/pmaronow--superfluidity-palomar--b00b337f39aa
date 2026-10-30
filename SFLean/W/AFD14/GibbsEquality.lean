module

public import SFLean.Full.Contrib.AFD.Dict
public import SFLean.W.THX005.FormEnergy
public import SFLean.W.THW024.GibbsAdapter

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD14

open SFLean.Full.Thermal.Energy

theorem gibbs_equality_vacuum (p : Parameters) (d : ThermalData p.geometry)
    (W : Point → ℝ) (hg : gibbsValid p d 0 W) :
    functional p W (gibbs p d 0 W) = freeEnergy p 0 W := by
  rw [freeEnergy_vacuum]
  simp [functional, stateKinetic, kinetic, expect, particleSum,
    THW024.vacuum_entropy hg.2.1]

theorem gibbs_equality_positive (p : Parameters) (d : ThermalData p.geometry)
    (hT : 0 < p.T) (hb : MinmaxBasisStatement p d) (j : ℕ) (hj : j ≠ 0)
    (W : Point → ℝ) (hW : boundedField W) (hg : gibbsValid p d j W) :
    functional p W (gibbs p d j W) = freeEnergy p j W := by
  let σ := gibbs p d j W
  let E : ℕ → ℝ := fun k => (spectralLevel p.geometry (radius p) j W k).toReal
  let Z : ℝ := (partition p j W).toReal
  let U : ℝ := stateKinetic σ - expect σ (particleSum W)
  have hσ : stateValid (radius p) univ σ := hg.2.1
  have hZ : 0 < Z := ENNReal.toReal_pos hg.1.1 hg.1.2
  have hn := THW024.state_nonzero_sector hσ
  obtain ⟨hf, he, ho, _⟩ := hb j (Nat.pos_of_ne_zero hj) hn W hW
  have henergy (k : ℕ) : fieldEnergy W (d.eigenjet j W k) = E k :=
    (THX005.eigenvalue_eq_fieldEnergy (he k) (ho.norm_eq_one k)).symm
  have hw (k : ℕ) : σ.weight k = Real.exp (-E k / p.T) / Z := by
    simp only [σ, gibbs, ite_eq_right hj, E, Z,
      THW024.heatWeight_of_finite (hf k).2 (hf k).1,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hlog (k : ℕ) : Real.log (σ.weight k) = -E k / p.T - Real.log Z := by
    rw [hw, Real.log_div (Real.exp_ne_zero _) hZ.ne', Real.log_exp]
  have hterm (k : ℕ) : -σ.weight k * Real.log (σ.weight k) =
      (σ.weight k * E k) / p.T + σ.weight k * Real.log Z := by
    rw [hlog]
    ring
  have hU : HasSum (fun k => σ.weight k * E k) U := by
    have h := THX005.state_fieldEnergy_hasSum hσ hg.2.2.1 hW
    change HasSum (fun k => σ.weight k * fieldEnergy W (d.eigenjet j W k)) U at h
    simpa only [henergy] using h
  have hS := THW024.state_entropy_hasSum hσ hg.2.2.2
  have hsplit : HasSum (fun k => -σ.weight k * Real.log (σ.weight k))
      (U / p.T + Real.log Z) := by
    simpa only [hterm, one_mul] using
      (hU.div_const p.T).add (hσ.2.1.mul_right (Real.log Z))
  have hentropy : entropy σ = U / p.T + Real.log Z := hS.unique hsplit
  change U - p.T * entropy σ = freeEnergy p j W
  rw [hentropy, freeEnergy, ite_eq_left hg.1]
  change U - p.T * (U / p.T + Real.log Z) = -p.T * Real.log Z
  field_simp [hT.ne']
  ring

theorem GibbsEqualityStatement_holds : SFLean.Full.Contrib.AFD.GibbsEqualityStatement := by
  intro q d hp hb _ j W hW hg
  by_cases hj : j = 0
  · subst j
    exact gibbs_equality_vacuum _ _ W hg
  · exact gibbs_equality_positive _ d hp.2.2.2.1 hb j hj W hW hg

end SFLean.Full.W.AFD14
