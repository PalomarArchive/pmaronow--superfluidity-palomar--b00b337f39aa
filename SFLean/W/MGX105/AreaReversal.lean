module

public import SFLean.Full.Area.AlgebraProofs
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX105
open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem meshTime_value (m k : ℕ) (hk : k ≤ 2 ^ m) :
    (meshTime m k).val = (k : ℝ) / (2 : ℝ) ^ m := by
  change min 1 ((k : ℝ) / (2 : ℝ) ^ m) = _
  apply min_eq_right
  apply (div_le_one (by positivity : (0 : ℝ) < 2 ^ m)).2
  exact_mod_cast hk

theorem reverseTime_meshTime (m k : ℕ) (hk : k ≤ 2 ^ m) :
    reverseTime (meshTime m k) = meshTime m (2 ^ m - k) := by
  apply Subtype.ext
  change 1 - (meshTime m k).val = (meshTime m (2 ^ m - k)).val
  rw [meshTime_value m k hk, meshTime_value m _ (Nat.sub_le _ _)]
  rw [Nat.cast_sub hk]
  simp only [Nat.cast_pow, Nat.cast_ofNat, sub_div]
  rw [div_self (by positivity : (2 : ℝ) ^ m ≠ 0)]

theorem dyadicPolygon_reverse (m : ℕ) (x : Path) :
    dyadicPolygon m (reversePath x) = fun k => dyadicPolygon m x k.rev := by
  funext k
  change x (reverseTime (meshTime m k.val)) = x (meshTime m k.rev.val)
  rw [reverseTime_meshTime m k.val (Nat.le_of_lt_succ k.is_lt)]
  congr 2
  simp only [Fin.val_rev, Nat.add_sub_add_right]

theorem cross3_reversal_edge (P Q a : R3) :
    cross3 (Q-a) (P-Q) = -cross3 (P-a) (Q-P) := by
  ext i
  fin_cases i <;>
    simp [cross3, crossProduct, PiLp.neg_apply] <;> ring

theorem polygonSum_reverse (n : ℕ) (v : Fin (n+1) → R3) (a : R3) :
    polygonSum (fun k => v k.rev) a = -polygonSum v a := by
  unfold polygonSum
  simp only [Fin.rev_castSucc, Fin.rev_succ]
  calc
    _ = (1/2 : ℝ) • ∑ k : Fin n,
        -cross3 (v k.rev.castSucc-a) (v k.rev.succ-v k.rev.castSucc) := by
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      exact cross3_reversal_edge _ _ a
    _ = _ := by
      rw [Finset.sum_neg_distrib, smul_neg]
      congr 2
      exact Equiv.sum_comp Fin.revPerm (fun k : Fin n =>
        cross3 (v k.castSucc-a) (v k.succ-v k.castSucc))

theorem singleLeftSum_reverse (m : ℕ) (a : R3) (x : Path) :
    singleLeftSum m a (reversePath x) = -singleLeftSum m a x := by
  rw [dyadic_polygon, dyadicPolygon_reverse, polygonSum_reverse, ← dyadic_polygon]

theorem singleArea_zero_of_not_converges {a : R3} {x : Path}
    (h : ¬ converges a x) : singleArea a x = 0 := by
  classical
  change ¬ ∃ v, Tendsto (fun m => singleLeftSum m a x) atTop (𝓝 v) at h
  simp only [singleArea, ite_eq_right h]

theorem converges_reverse (a : R3) (x : Path) :
    converges a (reversePath x) ↔ converges a x := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨-v, ?_⟩
    simpa only [singleLeftSum_reverse, neg_neg] using hv.neg
  · rintro ⟨v, hv⟩
    refine ⟨-v, ?_⟩
    simpa only [singleLeftSum_reverse] using hv.neg

theorem singleArea_reverse (a : R3) (x : Path) :
    singleArea a (reversePath x) = -singleArea a x := by
  classical
  by_cases hx : converges a x
  · apply singleArea_eq_of_tendsto
    simpa only [singleLeftSum_reverse] using (singleArea_tendsto hx).neg
  · rw [singleArea_zero_of_not_converges hx,
      singleArea_zero_of_not_converges (fun h => hx ((converges_reverse a x).mp h)),
      neg_zero]

end SFLean.Full.W.MGX105
