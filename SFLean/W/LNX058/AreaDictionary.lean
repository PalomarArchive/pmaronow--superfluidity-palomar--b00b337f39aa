module

public import SFLean.Full.NCRI.RouteInputs

@[expose] public section

/-! Router area and cyclic cross-product area agree on nearest-neighbor routes. -/

noncomputable section

open scoped BigOperators

namespace SFLean.Full.W.LNX058

open SFLean.Full.Routes

theorem edge_sum (P : List Vertex) (f : Vertex × Vertex → ℝ) :
    ((edges P).map f).sum = ∑ k ∈ Finset.range P.length,
      f (P.getD k default, P.getD ((k+1)%P.length) default) := by
  have hrot : P.drop 1 ++ P.take 1 = P.rotate 1 := by
    cases P with
    | nil => simp
    | cons x xs => exact (List.rotate_eq_drop_append_take (by simp)).symm
  have hedges : edges P = P.zip (P.rotate 1) := by rw [edges, hrot]
  have he : edges P = List.ofFn (fun k : Fin P.length =>
      (P.getD k default, P.getD ((k+1)%P.length) default)) := by
    rw [hedges]
    apply List.ext_getElem
    · simp only [List.length_zip, List.length_rotate, min_self, List.length_ofFn]
    · intro k h1 h2
      have hk : k < P.length := by
        simpa only [List.length_zip, List.length_rotate, min_self] using h1
      simp only [List.getElem_ofFn, List.getElem_zip, List.getElem_rotate,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
        List.getElem?_eq_getElem (Nat.mod_lt _ (Nat.zero_le k |>.trans_lt hk)),
        Option.getD_some]
  rw [he, List.map_ofFn, List.sum_ofFn]
  simpa only [Function.comp_apply] using Fin.sum_univ_eq_sum_range
    (fun k => f (P.getD k default, P.getD ((k+1)%P.length) default)) P.length

theorem cyclic_sum (n : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range n, f ((k+1)%n)) = ∑ k ∈ Finset.range n, f k := by
  cases n with
  | zero => simp
  | succ n =>
    calc
      (∑ k ∈ Finset.range (n+1), f ((k+1)%(n+1))) =
          (∑ k ∈ Finset.range n, f (k+1)) + f 0 := by
        rw [Finset.sum_range_succ]
        simp only [Nat.mod_self]
        congr 1
        apply Finset.sum_congr rfl
        intro k hk
        rw [Nat.mod_eq_of_lt (by have := Finset.mem_range.mp hk; omega)]
      _ = ∑ k ∈ Finset.range (n+1), f k := by rw [Finset.sum_range_succ']

theorem face_coordinate_product (x y : Vertex) (h : face x y) :
    ((intCoord y 0 : ℝ) - (intCoord x 0 : ℝ)) *
      ((intCoord y 1 : ℝ) - (intCoord x 1 : ℝ)) = 0 := by
  obtain ⟨i, hi, hrest⟩ := h
  by_cases h0 : (0 : Fin 3) = i
  · have heq : x.coord 1 = y.coord 1 := hrest 1 (by subst i; decide)
    simp only [intCoord, heq, sub_self, mul_zero]
  · have heq : x.coord 0 = y.coord 0 := hrest 0 h0
    simp only [intCoord, heq, sub_self, zero_mul]

theorem cyclic_area_identity (n : ℕ) (x y : ℕ → ℝ)
    (h : ∀ k < n, (x ((k+1)%n)-x k)*(y ((k+1)%n)-y k) = 0) :
    (∑ k ∈ Finset.range n, x k * (y ((k+1)%n)-y k)) =
      (1/2 : ℝ) * ∑ k ∈ Finset.range n,
        (x k*y ((k+1)%n)-y k*x ((k+1)%n)) := by
  have hs : (∑ k ∈ Finset.range n,
      (x ((k+1)%n)*y ((k+1)%n)-x k*y k)) = 0 := by
    rw [Finset.sum_sub_distrib, cyclic_sum n (fun k => x k*y k), sub_self]
  calc
    _ = (1/2 : ℝ) * (∑ k ∈ Finset.range n,
          (x k*y ((k+1)%n)-y k*x ((k+1)%n))) +
        (1/2 : ℝ) * (∑ k ∈ Finset.range n,
          (x ((k+1)%n)*y ((k+1)%n)-x k*y k)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      have hp := h k (Finset.mem_range.mp hk)
      nlinarith [hp]
    _ = _ := by rw [hs]; ring

theorem polygonArea_third (n : ℕ) (v : ℕ → SFLean.Full.NCRI.R3) :
    (SFLean.Full.NCRI.polygonArea n v) 2 =
      (1/2 : ℝ) * ∑ k ∈ Finset.range n,
        (v k 0 * v ((k+1)%n) 1 - v k 1 * v ((k+1)%n) 0) := by
  simp [SFLean.Full.NCRI.polygonArea, SFLean.Full.Defs.Paths.cross3,
    PiLp.smul_apply, crossProduct]

theorem AreaRouteDictionaryStatement_holds :
    SFLean.Full.NCRI.AreaRouteDictionaryStatement := by
  intro P hP
  rw [area, edge_sum, polygonArea_third]
  change (∑ k ∈ Finset.range P.length,
      (intCoord (P.getD k default) 0 : ℝ) *
        ((intCoord (P.getD ((k+1)%P.length) default) 1 : ℝ) -
          (intCoord (P.getD k default) 1 : ℝ))) = _
  exact cyclic_area_identity P.length
    (fun k => (intCoord (P.getD k default) 0 : ℝ))
    (fun k => (intCoord (P.getD k default) 1 : ℝ)) (by
      intro k hk
      simpa only [atCell, List.getD_eq_getElem?_getD] using
        face_coordinate_product _ _ (hP.1 k hk))

end SFLean.Full.W.LNX058
