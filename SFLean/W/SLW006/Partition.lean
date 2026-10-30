module

public import SFLean.Full.Slabs.AreaRefinements
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal

namespace SFLean.Full.W.SLW006
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

def boundaryTime (β δ : Duration) (m : ℕ) : Time :=
  clampTime ((∑ k : Fin (slabCount β δ),
    if k.val < m then (slabDuration β δ k).val else 0) / β.val)

theorem boundaryTime_zero (β δ : Duration) : boundaryTime β δ 0 = zeroTime := by
  apply Subtype.ext
  simp [boundaryTime, clampTime, zeroTime]

theorem boundaryTime_last (hs : ScheduleStatement) (β δ : Duration)
    (hδ : δ.val ≤ β.val) : boundaryTime β δ (slabCount β δ) = oneTime := by
  apply Subtype.ext
  simp [boundaryTime, clampTime, oneTime, hs β δ hδ |>.2.2.2.1,
    β.property.ne']

theorem prefixDuration_step (β δ : Duration) (j : Fin (slabCount β δ)) :
    (∑ k : Fin (slabCount β δ),
      if k.val < j.val + 1 then (slabDuration β δ k).val else 0) =
      prefixDuration β δ j + (slabDuration β δ j).val := by
  classical
  have he (k : Fin (slabCount β δ)) :
      (if k.val < j.val + 1 then (slabDuration β δ k).val else 0) =
      (if k.val < j.val then (slabDuration β δ k).val else 0) +
        (if k = j then (slabDuration β δ j).val else 0) := by
    by_cases h : k = j
    · subst k
      simp
    · have hne : k.val ≠ j.val := fun hh => h (Fin.ext hh)
      by_cases hlt : k.val < j.val
      · simp [h, hlt, Nat.lt_succ_of_lt hlt]
      · have hn : ¬ k.val < j.val + 1 := by omega
        simp [h, hlt, hn]
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp [prefixDuration]

theorem globalTime_zero (β δ : Duration) (j : Fin (slabCount β δ)) :
    globalTime β δ j zeroTime = boundaryTime β δ j.val := by
  simp [globalTime, boundaryTime, prefixDuration, zeroTime]

theorem globalTime_one (β δ : Duration) (j : Fin (slabCount β δ)) :
    globalTime β δ j oneTime = boundaryTime β δ (j.val + 1) := by
  simp only [globalTime, boundaryTime, oneTime, mul_one, prefixDuration_step]

theorem sum_boundary_increments (hs : ScheduleStatement) (β δ : Duration)
    (hδ : δ.val ≤ β.val) (f : Time → R3) :
    (∑ j : Fin (slabCount β δ),
      (f (globalTime β δ j oneTime) - f (globalTime β δ j zeroTime))) =
      f oneTime - f zeroTime := by
  simp_rw [globalTime_zero, globalTime_one]
  simpa only [boundaryTime_zero, boundaryTime_last hs β δ hδ] using
    (Fin.sum_univ_eq_sum_range (fun j =>
      f (boundaryTime β δ (j + 1)) - f (boundaryTime β δ j)) (slabCount β δ)).trans
      (Finset.sum_range_sub (fun m => f (boundaryTime β δ m)) (slabCount β δ))

end SFLean.Full.W.SLW006
