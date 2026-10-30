module

public import SFLean.Full.Routes.GeometryNodes
public import Mathlib.Data.List.Zip

@[expose] public section

namespace SFLean.Full.W.RTW022

open SFLean.Full.Routes

theorem consecutive_append_singleton {α : Type*} (P : List α) (a : α) :
    (P ++ [a]).consecutivePairs = P.zip (P.drop 1 ++ [a]) := by
  induction P with
  | nil => simp [List.consecutivePairs]
  | cons x P ih =>
    cases P with
    | nil => simp [List.consecutivePairs]
    | cons y P => simpa [List.consecutivePairs] using congrArg (List.cons (x,y)) ih

theorem consecutive_closure {K : ℕ} (P : List (Cell K)) :
    (P ++ P.take 1).consecutivePairs = edges P := by
  cases P with
  | nil => rfl
  | cons a P => simpa [edges] using consecutive_append_singleton (a :: P) a

theorem consecutive_split {α : Type*} (A B : List α) (a : α) :
    (A ++ a :: B).consecutivePairs =
      (A ++ [a]).consecutivePairs ++ (a :: B).consecutivePairs := by
  induction A with
  | nil => simp [List.consecutivePairs]
  | cons x A ih =>
    cases A with
    | nil => simp [List.consecutivePairs]
    | cons y A => simpa [List.consecutivePairs] using congrArg (List.cons (x,y)) ih

theorem repeat_indices {K : ℕ} {W : List (Cell K)} {i j : ℕ}
    (h : (i,j) ∈ repeats W) : i < j ∧ j < W.length ∧ atCell W i = atCell W j := by
  simp only [repeats, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_filter, decide_eq_true_eq] at h
  obtain ⟨j', hj, i', ⟨hi, he⟩, hp⟩ := h
  cases hp
  exact ⟨hi, hj, he⟩

theorem repeat_split {K : ℕ} {W : List (Cell K)} {i j : ℕ}
    (hij : i < j) (hj : j < W.length) (he : atCell W i = atCell W j) :
    ∃ A B C a, W = A ++ a :: B ++ a :: C ∧
      (W.drop i).take (j-i) = a :: B ∧
      W.take (i+1) ++ W.drop (j+1) = A ++ a :: C := by
  have hi : i < W.length := Nat.lt_trans hij hj
  have he' : W[i] = W[j] := by
    simpa only [atCell, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj, Option.getD_some] using he
  let A := W.take i
  let B := (W.drop (i+1)).take (j-(i+1))
  let C := W.drop (j+1)
  have hmid : W.drop (i+1) = B ++ W.drop j := by
    dsimp [B]
    have hnum : i+1+(j-(i+1)) = j := by omega
    simpa [List.drop_drop, hnum] using
      (List.take_append_drop (j-(i+1)) (W.drop (i+1))).symm
  have hW : W = A ++ W[i] :: B ++ W[i] :: C := by
    calc
      W = W.take i ++ W.drop i := (List.take_append_drop i W).symm
      _ = A ++ W[i] :: B ++ W[i] :: C := by
        rw [List.drop_eq_getElem_cons hi, hmid, List.drop_eq_getElem_cons hj, ← he']
        simp [A, C, List.append_assoc]
  refine ⟨A, B, C, W[i], hW, ?_, ?_⟩
  · rw [List.drop_eq_getElem_cons hi, hmid]
    have hb : B.length = j-(i+1) := by simp [B]; omega
    have hd : j-i = B.length+1 := by omega
    rw [hd]
    simp
  · change W.take (i+1) ++ C = A ++ W[i] :: C
    rw [List.take_succ_eq_append_getElem hi]
    simp only [A, List.append_assoc, List.singleton_append]

theorem repeat_mem {K : ℕ} {W : List (Cell K)} {i j : ℕ}
    (hi : i < j) (hj : j < W.length) (he : atCell W i = atCell W j) :
    (i,j) ∈ repeats W := by
  apply List.mem_flatMap.mpr
  refine ⟨j, List.mem_range.mpr hj, List.mem_map.mpr ⟨i, ?_, rfl⟩⟩
  simp [hi, he]

theorem consecutive_of_no_repeat {K : ℕ} (W : List (Cell K))
    (hl : W.head? = W.getLast?) (hr : repeats W = []) :
    W.consecutivePairs = [] := by
  have hn : W.length ≤ 1 := by
    by_contra hn
    have hlen : 1 < W.length := by omega
    have he : atCell W 0 = atCell W (W.length-1) := by
      unfold atCell
      rw [← List.getLast?_eq_getElem?, ← List.head?_eq_getElem?, hl]
    have hm := repeat_mem (by omega : 0 < W.length-1) (by omega) he
    simp [hr] at hm
  cases W with
  | nil => rfl
  | cons a W =>
    cases W with
    | nil => rfl
    | cons b W => simp at hn

theorem erase_loop_endpoints {α : Type*} (A B C : List α) (a : α)
    (hl : (A ++ a :: B ++ a :: C).head? = (A ++ a :: B ++ a :: C).getLast?) :
    (A ++ a :: C).head? = (A ++ a :: C).getLast? := by
  cases A <;> cases C <;>
    simp_all [List.getLast?_cons, List.getLast?_append]

theorem erase_loop_edges {K : ℕ} (A B C : List (Cell K)) (a : Cell K) :
    (edges (a :: B) ++ (A ++ a :: C).consecutivePairs).Perm
      (A ++ a :: B ++ a :: C).consecutivePairs := by
  simp only [List.append_assoc, List.cons_append]
  rw [consecutive_split A C a, consecutive_split A (B ++ a :: C) a]
  have hs := consecutive_split (a :: B) C a
  simp only [List.cons_append] at hs
  rw [hs]
  have he : (a :: B ++ [a]).consecutivePairs = edges (a :: B) :=
    consecutive_closure (a :: B)
  simp only [List.cons_append] at he
  rw [he]
  exact List.perm_append_comm_assoc _ _ _

theorem cyclesAux_edges {K : ℕ} (n : ℕ) (W : List (Cell K))
    (hlen : W.length ≤ n+1) (hl : W.head? = W.getLast?) :
    ((cyclesAux n W).flatMap edges).Perm W.consecutivePairs := by
  induction n generalizing W with
  | zero =>
    cases W with
    | nil => exact List.Perm.refl _
    | cons a W =>
      cases W with
      | nil => exact List.Perm.refl _
      | cons b W => simp at hlen
  | succ n ih =>
    cases hr : repeats W with
    | nil =>
      rw [cyclesAux, hr, List.flatMap_nil, consecutive_of_no_repeat W hl hr]
    | cons p ps =>
      obtain ⟨i,j⟩ := p
      have hm : (i,j) ∈ repeats W := by simp [hr]
      obtain ⟨hij, hj, he⟩ := repeat_indices hm
      obtain ⟨A, B, C, a, hW, hc, hw⟩ := repeat_split hij hj he
      rw [cyclesAux, hr, List.flatMap_cons, hc, hw]
      have hn : (A ++ a :: C).length ≤ n+1 := by
        rw [hW] at hlen
        simp only [List.length_append, List.length_cons] at hlen ⊢
        omega
      have hloop := erase_loop_endpoints A B C a (hW ▸ hl)
      exact ((ih _ hn hloop).append_left _).trans (hW ▸ erase_loop_edges A B C a)

theorem cycles_edges_perm {K : ℕ} (P : List (Cell K)) :
    ((cycles P).flatMap edges).Perm (edges P) := by
  rw [cycles, ← consecutive_closure]
  apply cyclesAux_edges
  · simp only [List.length_append, List.length_take]
    omega
  · cases P <;> simp [List.getLast?_cons, List.getLast?_append]

end SFLean.Full.W.RTW022
