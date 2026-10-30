module

public import SFLean.Full.Routes.GeometryNodes
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Zip

@[expose] public section

namespace SFLean.Full.W.RTW021

open SFLean.Full.Routes

def pathEdges {α : Type*} (W : List α) : List (α × α) := W.zip W.tail

theorem pathEdges_append {α : Type*} (A B : List α) (x : α) :
    pathEdges (A ++ x :: B) = pathEdges (A ++ [x]) ++ pathEdges (x :: B) := by
  induction A with
  | nil => simp [pathEdges]
  | cons a A ih =>
    cases A with
    | nil => simp [pathEdges]
    | cons b A => simpa [pathEdges] using congrArg (List.cons (a,b)) ih

theorem pathEdges_concat {α : Type*} (P : List α) (x : α) :
    pathEdges (P ++ [x]) = P.zip (P.drop 1 ++ [x]) := by
  induction P with
  | nil => simp [pathEdges]
  | cons a P ih =>
    cases P with
    | nil => simp [pathEdges]
    | cons b P => simpa [pathEdges] using congrArg (List.cons (a,b)) ih

theorem pathEdges_loop {K : ℕ} (W : List (Cell K))
    (h : W.getLast? = W.head?) : pathEdges W = edges W.dropLast := by
  cases W using List.reverseRecOn with
  | nil => rfl
  | append_singleton P x ih =>
    cases P with
    | nil => rfl
    | cons a P =>
      have hx : x = a := by
        rw [List.getLast?_concat] at h
        exact Option.some.inj h
      subst x
      rw [List.dropLast_concat]
      exact pathEdges_concat (a :: P) a

theorem pathEdges_splice {α : Type*} (A M B : List α) (x : α) :
    (pathEdges (x :: M ++ [x]) ++ pathEdges (A ++ x :: B)).Perm
      (pathEdges (A ++ x :: M ++ x :: B)) := by
  simp only [List.append_assoc, List.cons_append]
  rw [pathEdges_append A B x, pathEdges_append A (M ++ x :: B) x]
  rw [show pathEdges (x :: (M ++ x :: B)) =
    pathEdges (x :: M ++ [x]) ++ pathEdges (x :: B) from pathEdges_append (x :: M) B x]
  simpa [List.append_assoc] using
    (show (pathEdges (x :: M ++ [x]) ++ pathEdges (A ++ [x])).Perm
      (pathEdges (A ++ [x]) ++ pathEdges (x :: M ++ [x])) from
      List.perm_append_comm).append_right (pathEdges (x :: B))

theorem splice_endpoints {α : Type*} (A M B : List α) (x : α) :
    (A ++ x :: B).head? = (A ++ x :: M ++ x :: B).head? ∧
    (A ++ x :: B).getLast? = (A ++ x :: M ++ x :: B).getLast? := by
  constructor
  · cases A <;> simp
  · cases B using List.reverseRecOn <;>
      simp only [← List.append_assoc, ← List.cons_append,
        List.getLast?_concat]

theorem atCell_eq_getElem {K : ℕ} (W : List (Cell K)) (i : ℕ) (hi : i < W.length) :
    atCell W i = W[i] := by simp [atCell, List.getElem?_eq_getElem hi]

theorem length_edges {K : ℕ} (P : List (Cell K)) : (edges P).length = P.length := by
  cases P <;> simp [edges]

theorem getElem_edges {K : ℕ} (P : List (Cell K)) (i : ℕ) (hi : i < P.length) :
    (edges P)[i]'(by rw [length_edges]; exact hi) =
      (atCell P i, atCell P ((i+1) % P.length)) := by
  have hp : 0 < P.length := by omega
  simp only [edges, List.getElem_zip]
  rw [atCell_eq_getElem P i hi,
    atCell_eq_getElem P _ (Nat.mod_lt _ hp)]
  congr 1
  by_cases h : i+1 < P.length
  · have hd : i < (P.drop 1).length := by simp only [List.length_drop]; omega
    simp only [List.getElem_append_left hd, List.getElem_drop,
      Nat.mod_eq_of_lt h, Nat.add_comm]
  · have he : i+1 = P.length := by omega
    rw [List.getElem_append_right (by simp; omega), List.getElem_take]
    simp [he, show i - (P.length - 1) = 0 by omega]

theorem closed_iff_edges {K : ℕ} (P : List (Cell K)) :
    closed P ↔ ∀ e ∈ edges P, face e.1 e.2 := by
  constructor
  · intro h e he
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    have hi' : i < P.length := by simpa [length_edges] using hi
    simpa [getElem_edges P i hi'] using h i hi'
  · intro h i hi
    have he := h _ (List.getElem_mem (l := edges P) (n := i)
      (by simpa [length_edges] using hi))
    simpa [getElem_edges P i hi] using he

theorem face_ne {K : ℕ} {x y : Cell K} (h : face x y) : x ≠ y := by
  rintro rfl
  obtain ⟨i, hi, _⟩ := h
  cases K <;> simp [coordDist] at hi

theorem closed_length {K : ℕ} {P : List (Cell K)} (h : closed P) (hn : P ≠ []) :
    2 ≤ P.length := by
  cases P with
  | nil => exact (hn rfl).elim
  | cons a P =>
    cases P with
    | nil => exact (face_ne (h 0 (by simp)) (by simp [atCell])).elim
    | cons b P => simp

theorem closed_dropLast {K : ℕ} (W : List (Cell K))
    (hl : W.getLast? = W.head?)
    (hf : ∀ e ∈ pathEdges W, face e.1 e.2) : closed W.dropLast := by
  rw [closed_iff_edges, ← pathEdges_loop W hl]
  exact hf

theorem close_edges {K : ℕ} (P : List (Cell K)) :
    pathEdges (P ++ P.take 1) = edges P := by
  cases P with
  | nil => rfl
  | cons a P => exact pathEdges_concat (a :: P) a

theorem close_endpoints {K : ℕ} (P : List (Cell K)) :
    (P ++ P.take 1).getLast? = (P ++ P.take 1).head? := by
  cases P with
  | nil => rfl
  | cons a P => exact List.getLast?_concat

end SFLean.Full.W.RTW021
