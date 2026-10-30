module

public import SFLean.Full.Routes.NominalNodes

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators Classical

namespace SFLean.Full.W.RTW055
open SFLean.Full.Routes

theorem pair_sum_le (f : ℕ → ℝ) (u v : ℕ) (b : ℝ) (hb : 0 ≤ b)
    (hf : ∀ t, f t ≤ b) : (∑ t ∈ ({u,v} : Finset ℕ), f t) ≤ 2*b := by
  by_cases huv : u = v
  · subst v
    simp only [Finset.insert_eq_of_mem (Finset.mem_singleton_self u), Finset.sum_singleton]
    linarith [hf u]
  · simpa only [Finset.sum_pair huv, two_mul] using add_le_add (hf u) (hf v)

theorem winding_tests_bounds (hpoint : WindingPointwiseTestsStatement)
    (R Rc K : ℕ) (hRc : 1 ≤ Rc) (hK : 20 ≤ K) (u : ℕ)
    (z : WindingSeed K × WindingSeed K) :
    (0 ≤ (windingTests K R Rc).hard u z ∧ (windingTests K R Rc).hard u z ≤ 1) ∧
    (0 ≤ (windingTests K R Rc).soft u z ∧ (windingTests K R Rc).soft u z ≤ 1) := by
  have hp := (hpoint R Rc K hRc hK z.2).1
  have hh (x : Cell K) : hardTest (R+1) (winding K z.2) x ≤ 3*(2*(R:ℝ)+3) := by
    have h := (hp.1 x).2
    push_cast at h
    nlinarith
  have hs (x : Cell K) : softTest Rc (winding K z.2) x ≤ 6*((Rc:ℝ)+1) := by
    have h := (hp.2 x).2
    nlinarith
  constructor
  · constructor
    · apply div_nonneg
      · exact Finset.sum_nonneg fun t _ => (hp.1 _).1
      · positivity
    · apply (div_le_one (by positivity : 0 < 6*(2*(R:ℝ)+3))).mpr
      have h := pair_sum_le
        (fun t => hardTest (R+1) (winding K z.2) (project K (windingBase K z.1 t)))
        u (K-u) (3*(2*(R:ℝ)+3)) (by positivity) (fun t => hh _)
      nlinarith
  · constructor
    · apply div_nonneg
      · exact Finset.sum_nonneg fun t _ => (hp.2 _).1
      · positivity
    · apply (div_le_one (by positivity : 0 < 12*((Rc:ℝ)+1))).mpr
      have h := pair_sum_le
        (fun t => softTest Rc (winding K z.2) (project K (windingBase K z.1 t)))
        u (K-u) (6*((Rc:ℝ)+1)) (by positivity) (fun t => hs _)
      nlinarith

end SFLean.Full.W.RTW055
