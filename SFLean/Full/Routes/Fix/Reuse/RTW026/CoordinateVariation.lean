module

-- Reused proof work from RTW026.
public import SFLean.Full.Routes.Fix.Reuse.RTW026.Area
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace SFLean.Full.Routes.Fix.Reuse.RTW026

open SFLean.Full.Routes

theorem cyclic_next_getElem? {α : Type*} (P : List α) (i : ℕ) (hi : i < P.length) :
    (P.drop 1 ++ P.take 1)[i]? = P[(i + 1) % P.length]? := by
  by_cases h : i + 1 < P.length
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_drop]
    rw [Nat.mod_eq_of_lt h, Nat.add_comm]
  · have he : i + 1 = P.length := by omega
    rw [List.getElem?_append_right (by simp; omega)]
    have hd : i - (P.drop 1).length = 0 := by simp; omega
    rw [hd, List.getElem?_take_of_lt (by omega), he, Nat.mod_self]

theorem face_of_mem_edges (P : List Vertex) (hc : closed P)
    (e : Vertex × Vertex) (he : e ∈ edges P) : face e.1 e.2 := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  have hp := List.getElem?_zip_eq_some.mp hi
  have hi' : i < P.length := (List.getElem?_eq_some_iff.mp hp.1).1
  have hnext := cyclic_next_getElem? P i hi'
  have hx : atCell P i = e.1 := by simp [atCell, hp.1]
  have hy : atCell P ((i + 1) % P.length) = e.2 := by
    unfold atCell
    rw [← hnext, hp.2]
    rfl
  simpa only [hx, hy] using hc i hi'

theorem natAbs_sub_symm (a b : ℤ) : (a - b).natAbs = (b - a).natAbs := by
  rw [← Int.natAbs_neg, neg_sub]

theorem face_variation_le_one (x y : Vertex) (h : face x y) :
    (intCoord y 0 - intCoord x 0).natAbs +
      (intCoord y 1 - intCoord x 1).natAbs ≤ 1 := by
  obtain ⟨i, hi, hj⟩ := h
  fin_cases i
  · have hy : intCoord x 1 = intCoord y 1 := hj 1 (by decide)
    change (intCoord x 0 - intCoord y 0).natAbs = 1 at hi
    simpa only [hy, sub_self, Int.natAbs_zero, Nat.add_zero, natAbs_sub_symm] using hi.le
  · have hx : intCoord x 0 = intCoord y 0 := hj 0 (by decide)
    change (intCoord x 1 - intCoord y 1).natAbs = 1 at hi
    simpa only [hx, sub_self, Int.natAbs_zero, Nat.zero_add, natAbs_sub_symm] using hi.le
  · have hx : intCoord x 0 = intCoord y 0 := hj 0 (by decide)
    have hy : intCoord x 1 = intCoord y 1 := hj 1 (by decide)
    simp only [hx, hy, sub_self, Int.natAbs_zero, Nat.add_zero, Nat.zero_le]

theorem variation_sum_le_length (P : List Vertex) (hc : closed P) :
    variation P 0 + variation P 1 ≤ P.length := by
  have h : ∀ e ∈ edges P,
      (intCoord e.2 0 - intCoord e.1 0).natAbs +
        (intCoord e.2 1 - intCoord e.1 1).natAbs ≤ 1 := by
    intro e he
    exact face_variation_le_one e.1 e.2 (face_of_mem_edges P hc e he)
  have hs : ∀ l : List (Vertex × Vertex),
      (∀ e ∈ l, (intCoord e.2 0 - intCoord e.1 0).natAbs +
        (intCoord e.2 1 - intCoord e.1 1).natAbs ≤ 1) →
      (l.map fun e => (intCoord e.2 0 - intCoord e.1 0).natAbs).sum +
        (l.map fun e => (intCoord e.2 1 - intCoord e.1 1).natAbs).sum ≤ l.length := by
    intro l hl
    induction l with
    | nil => simp
    | cons e l ih =>
      have he := hl e (by simp)
      have ht := ih (fun a ha => hl a (by simp [ha]))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have hs' := hs (edges P) h
  have hlen : (edges P).length = P.length := by
    cases P <;> simp [edges]
  simpa only [variation, hlen] using hs'

end SFLean.Full.Routes.Fix.Reuse.RTW026
