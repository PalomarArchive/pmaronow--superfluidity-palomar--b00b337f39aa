module

public import SFLean.Full.Contrib.AFD15.FiniteTrace
public import SFLean.W.AFD15.Scalar
public import SFLean.W.AFD15.HeatTrace
public import SFLean.W.THX005.FormEnergy
public import SFLean.W.THW062.EntropyBasics

@[expose] public section

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD15
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.AFD15

theorem state_heat_sum_le_partition
    (ht : FiniteFormHeatTraceStatement)
    (q : SFLean.Full.Contrib.SUPT.Job)
    (hp : parametersValid (SFLean.Full.Contrib.AFD.energy q))
    {j : ℕ} (hj : 0 < j) {W : Point → ℝ} (hW : boundedField W)
    {σ : State (SFLean.Full.Contrib.AFD.energy q).geometry j}
    (hσ : stateValid (radius (SFLean.Full.Contrib.AFD.energy q)) univ σ) :
    (∑' i : {i : ℕ // 0 < σ.weight i},
      ENNReal.ofReal (Real.exp (-fieldEnergy W (σ.vector i.val) / q.T.val))) ≤
      partition (SFLean.Full.Contrib.AFD.energy q) j W := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  have h := ht q hp j hj W hW s
    (fun i => σ.vector i.val.val)
    (fun i => (hσ.2.2.1 i.val.val i.val.property).1)
    ((THW062.positive_spectral_vectors_orthonormal
      (THW062.spectralStateValid_of_stateValid hσ)).comp
        (fun i : s => i.val) Subtype.val_injective)
  rw [← Finset.sum_coe_sort s (fun i =>
    ENNReal.ofReal (Real.exp (-fieldEnergy W (σ.vector i.val) / q.T.val)))]
  exact h

theorem gibbs_variation_of_state_heat (p : Parameters) (hT : 0 < p.T)
    (ht : ∀ j : ℕ, 0 < j → ∀ W : Point → ℝ, boundedField W →
      ∀ σ : State p.geometry j, stateValid (radius p) univ σ →
        (∑' i : {i : ℕ // 0 < σ.weight i},
          ENNReal.ofReal (Real.exp (-fieldEnergy W (σ.vector i.val) / p.T))) ≤
          partition p j W) : GibbsVariationStatement p := by
  intro j W hW hZ σ hσ hK hS _
  by_cases hj : j = 0
  · subst j
    exact THW024.gibbs_variation_vacuum _ W σ hσ
  have hheat := ht j (Nat.pos_of_ne_zero hj) W hW σ hσ
  have hheatfin := ne_top_of_le_ne_top hZ.2 hheat
  have hheatR : Summable (fun i : {i : ℕ // 0 < σ.weight i} =>
      Real.exp (-fieldEnergy W (σ.vector i.val) / p.T)) := by
    simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
      ENNReal.summable_toReal hheatfin
  have hheatbound : (∑' i : {i : ℕ // 0 < σ.weight i},
      Real.exp (-fieldEnergy W (σ.vector i.val) / p.T)) ≤
      (partition p j W).toReal := by
    have h := ENNReal.toReal_mono hZ.2 hheat
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)] at h
    simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using h
  have henergy : HasSum
      (fun i : {i : ℕ // 0 < σ.weight i} =>
        σ.weight i.val * fieldEnergy W (σ.vector i.val))
      (stateKinetic σ - expect σ (particleSum W)) := by
    apply (hasSum_subtype_iff_of_support_subset (s := {i | 0 < σ.weight i}) ?_).mpr
      (THX005.state_fieldEnergy_hasSum hσ hK hW)
    intro i hi
    have hwi : σ.weight i ≠ 0 := by
      intro hz
      exact hi (by simp [hz])
    exact lt_of_le_of_ne (hσ.1 i) (Ne.symm hwi)
  have hspec := THW062.spectralStateValid_of_stateValid hσ
  have h := gibbs_bound_of_heat_sum (p := fun i : {i : ℕ // 0 < σ.weight i} => σ.weight i.val)
    hT (ENNReal.toReal_pos hZ.1 hZ.2)
    (fun i => hσ.1 i.val) (THW062.positive_weights_hasSum hspec) henergy
    (THW062.positive_entropy_hasSum hspec hS) hheatR hheatbound
  simpa only [freeEnergy, ite_eq_left hZ, functional] using h

/-- The native Gibbs inequality reduces to a finite-family heat-trace bound. -/
theorem GibbsVariationStatement_of_finite_trace
    (ht : FiniteFormHeatTraceStatement) :
    SFLean.Full.Contrib.AFD.GibbsVariationStatement := by
  intro q hp
  apply gibbs_variation_of_state_heat (SFLean.Full.Contrib.AFD.energy q) hp.2.2.2.1
  intro j hj W hW σ hσ
  simpa only [show (SFLean.Full.Contrib.AFD.energy q).T = q.T.val from rfl] using
    state_heat_sum_le_partition ht q hp hj hW hσ

theorem GibbsVariationStatement_holds :
    SFLean.Full.Contrib.AFD.GibbsVariationStatement :=
  GibbsVariationStatement_of_finite_trace FiniteFormHeatTraceStatement_holds

end SFLean.Full.W.AFD15
