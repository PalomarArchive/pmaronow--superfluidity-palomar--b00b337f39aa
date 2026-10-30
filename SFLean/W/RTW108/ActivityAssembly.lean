module

public import SFLean.Full.Routes.Splits
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open scoped BigOperators
open SFLean.Full.Routes

namespace SFLean.Full.W.RTW108

theorem cast_foldl_min (l : List ℕ) (a : ℕ) :
    ((l.foldl min a : ℕ) : ℝ) = (l.map fun n : ℕ => (n : ℝ)).foldl min (a : ℝ) := by
  induction l generalizing a with
  | nil => rfl
  | cons n l ih =>
      simpa only [List.foldl_cons, List.map_cons, Nat.cast_min] using ih (min a n)

theorem softContact_eq_pointDistance_sum {K : ℕ} (Rc : ℕ) (P Q : List (Cell K))
    (hQ : Q ≠ []) :
    softContact Rc P Q =
      (P.map fun z => Real.exp (-(pointDistance z Q : ℝ) / Rc)).sum := by
  simp [softContact, hQ, pointDistance, cast_foldl_min, List.map_eq_flatMap]

theorem ActivityAssemblyStatement_holds :
    SFLean.Full.Routes.ActivityAssemblyStatement := by
  intro animalCount geometricSeries K Rc P Q p c hK hRc hP hQ hp hc hq
  obtain ⟨hsummable, hcount⟩ := animalCount K Rc P Q p c hK hRc hP hQ hp hc hq
  refine ⟨hsummable, hcount.trans ?_⟩
  have hq0 : 0 ≤ qvalue Rc p c := by
    unfold qvalue
    positivity
  have hsum (L : List (Cell K)) :
      (L.map fun z => ∑' m : ℕ,
        if pointDistance z Q ≤ Rc * (m + 2) then (qvalue Rc p c) ^ (m + 1) else 0).sum ≤
      (Real.exp 1 * Real.sqrt (qvalue Rc p c) / (1 - Real.sqrt (qvalue Rc p c))) *
        (L.map fun z => Real.exp (-(pointDistance z Q : ℝ) / Rc)).sum := by
    induction L with
    | nil => simp
    | cons z L ih =>
        simpa only [List.map_cons, List.sum_cons, mul_add] using
          add_le_add (geometricSeries Rc (pointDistance z Q) (qvalue Rc p c)
            hRc hq0 hq).2 ih
  calc
    _ ≤ (2 * (Rc : ℝ) + 1) ^ 3 *
        ((Real.exp 1 * Real.sqrt (qvalue Rc p c) / (1 - Real.sqrt (qvalue Rc p c))) *
          (P.map fun z => Real.exp (-(pointDistance z Q : ℝ) / Rc)).sum) :=
      mul_le_mul_of_nonneg_left (hsum P) (by positivity)
    _ = zeta Rc p c * softContact Rc P Q := by
      rw [softContact_eq_pointDistance_sum Rc P Q hQ]
      unfold zeta
      ring

end SFLean.Full.W.RTW108
