module

public import SFLean.Full.Contrib.DEDUP.Insertion
public import SFLean.W.THW039.L2
public import SFLean.W.THW008.Coordinates
public import SFLean.W.THW021.Integrability

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.DEDUP07
open SFLean.Full.Thermal.Energy

theorem localOccupancy_le {n : ℕ} (g : Geometry) (r : ℝ) (w : Orbital)
    (X : Config n) : localOccupancy g r w X ≤ n := by
  classical
  simpa only [localOccupancy, Finset.card_univ, Fintype.card_fin] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n))
      (fun i => ∃ y ∈ tsupport w.value, distance g (X i) y ≤ 2*r)

theorem insertion_budget {p : Parameters} {w : Orbital} {C : ℝ}
    (hp : parametersValid p) (hC : 1 ≤ C)
    (hbound : w.bound ≤ 2 / size p.geometry)
    (hsmall : (4*C)*p.alpha^3/(density p)^2 ≤ 1/4) :
    C*w.bound*(2*p.N)*(radius p)^3 ≤ 1/4 := by
  have hV := hp.1.2
  have hN : (p.N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp.2.1)
  have hr : 0 ≤ radius p := (div_pos hp.2.2.1 hp.2.2.2.2).le
  calc
    _ ≤ C*(2 / size p.geometry)*(2*p.N)*(radius p)^3 := by
      gcongr
    _ = (4*C)*p.alpha^3/(density p)^2 := by
      dsimp only [radius, density]
      field_simp [ne_of_gt hV, hN]; ring
    _ ≤ 1/4 := hsmall

theorem insertion_cost {p : Parameters} {w : Orbital} {C Cins : ℝ}
    (hp : parametersValid p) (ha : 1 ≤ p.alpha) (hC : 1 ≤ C)
    (hbound : w.bound ≤ 2 / size p.geometry) (hcost : w.cost ≤ 1)
    (hins : 5*C ≤ Cins) :
    C*(w.cost+w.bound*(2*p.N)*radius p) ≤ Cins*p.alpha := by
  have hV := hp.1.2
  have hN : (p.N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp.2.1)
  have hr : 0 ≤ radius p := (div_pos hp.2.2.1 hp.2.2.2.2).le
  have hterm : w.bound*(2*p.N)*radius p ≤ 4*p.alpha := by
    calc
      _ ≤ (2 / size p.geometry)*(2*p.N)*radius p := by gcongr
      _ = 4*p.alpha := by
        dsimp only [radius, density]
        field_simp [ne_of_gt hV, hN]; ring
  have hlocal : w.cost+w.bound*(2*p.N)*radius p ≤ 5*p.alpha := by linarith
  calc
    _ ≤ C*(5*p.alpha) := mul_le_mul_of_nonneg_left hlocal (by linarith)
    _ = (5*C)*p.alpha := by ring
    _ ≤ Cins*p.alpha := mul_le_mul_of_nonneg_right hins hp.2.2.1.le

theorem bosonic_scalar_symmetry {g : Geometry} {r : ℝ} {n : ℕ}
    {u : Jet g n} (hu : u ∈ formDomain g r n univ true)
    (π : Equiv.Perm (Fin n)) :
    (fun X => u.1 (fun i => X (π i))) =ᵐ[configLaw g n] u.1 := by
  have he : SFLean.Full.W.THW039.permutationScalarCLM g π u.1 = u.1 := by
    apply closure_minimal (s := smoothCore g r n univ true) ?_ ?_ hu
    · rintro v ⟨f, _, _, _, _, hs, hf, _, rfl⟩
      apply Lp.ext
      have hcoe := Lp.coeFn_compMeasurePreserving (hf.toLp f)
        (SFLean.Full.W.THW039.measurePreserving_permuteConfig g π)
      have hcomp := (SFLean.Full.W.THW039.measurePreserving_permuteConfig g π).quasiMeasurePreserving.ae hf.coeFn_toLp
      filter_upwards [hcoe, hcomp, hf.coeFn_toLp] with X h1 h2 h3
      exact h1.trans (h2.trans ((hs rfl π X).trans h3.symm))
    · exact isClosed_eq
        ((SFLean.Full.W.THW039.permutationScalarCLM g π).continuous.comp continuous_fst)
        continuous_fst
  have hcoe : SFLean.Full.W.THW039.permutationScalarCLM g π u.1
      =ᵐ[configLaw g n] fun X => u.1 (fun i => X (π i)) :=
    Lp.coeFn_compMeasurePreserving u.1
      (SFLean.Full.W.THW039.measurePreserving_permuteConfig g π)
  rw [he] at hcoe
  exact hcoe.symm

end SFLean.Full.W.DEDUP07
