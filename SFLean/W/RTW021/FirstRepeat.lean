module

public import SFLean.W.RTW021.ListWalk

@[expose] public section

namespace SFLean.Full.W.RTW021

open SFLean.Full.Routes

theorem mem_repeats {K : ℕ} (W : List (Cell K)) (i j : ℕ) :
    (i,j) ∈ repeats W ↔ i < j ∧ j < W.length ∧ atCell W i = atCell W j := by
  simp only [repeats, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_filter, Prod.mk.injEq]
  aesop

theorem repeats_order {K : ℕ} (W : List (Cell K)) :
    (repeats W).Pairwise (fun a b => a.2 ≤ b.2) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro j hj
    apply List.pairwise_map.mpr
    apply List.pairwise_iff_getElem.mpr
    intros
    exact Nat.le_refl j
  · apply List.pairwise_lt_range.imp
    intro a b hab x hx y hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    exact hab.le

theorem first_repeat {K : ℕ} (W : List (Cell K)) (i j : ℕ) (rest : List (ℕ × ℕ))
    (hr : repeats W = (i,j) :: rest) :
    i < j ∧ j < W.length ∧ atCell W i = atCell W j ∧ (W.take j).Nodup := by
  have hm := (mem_repeats W i j).mp (hr ▸ List.mem_cons_self)
  refine ⟨hm.1, hm.2.1, hm.2.2, ?_⟩
  apply List.nodup_iff_getElem?_ne_getElem?.mpr
  intro a b hab hb he
  have hb' : b < j := lt_of_lt_of_le hb (List.length_take_le _ _)
  have haW : a < W.length := by omega
  have hbW : b < W.length := by omega
  have he' : atCell W a = atCell W b := by
    simpa [atCell, List.getElem?_take, show a < j by omega, hb'] using
      congrArg (fun z => z.getD default) he
  have hmem := (mem_repeats W a b).mpr ⟨hab, hbW, he'⟩
  have ho := repeats_order W
  rw [hr] at ho hmem
  rcases List.mem_cons.mp hmem with hmem | hmem
  · have := Prod.mk.inj hmem
    omega
  · have := (List.pairwise_cons.mp ho).1 (a,b) hmem
    omega

theorem split_at_repeat {K : ℕ} (W : List (Cell K)) (i j : ℕ)
    (hi : i < j) (hj : j < W.length) (he : atCell W i = atCell W j) :
    ∃ A M B x, W = A ++ x :: M ++ x :: B ∧
      A.length = i ∧ M.length + 1 = j-i ∧
      (W.drop i).take (j-i) = x :: M ∧
      W.take (i+1) ++ W.drop (j+1) = A ++ x :: B := by
  let A := W.take i
  let M := (W.drop (i+1)).take (j-i-1)
  let B := W.drop (j+1)
  let x := atCell W i
  have hiW : i < W.length := by omega
  have hx : W[i] = x := (atCell_eq_getElem W i hiW).symm
  have hy : W[j] = x := by rw [← atCell_eq_getElem W j hj, ← he]
  have h₁ : W.take (i+1) = A ++ [x] := by
    simpa [A, hx] using List.take_succ_eq_append_getElem hiW
  have h₂ : W.take j = A ++ x :: M := by
    have hidx : j = (i+1)+(j-i-1) := by omega
    rw [hidx, List.take_add, h₁]
    rw [List.append_assoc]
    rfl
  have h₃ : W.take (j+1) = (A ++ x :: M) ++ [x] := by
    simpa [h₂, hy] using List.take_succ_eq_append_getElem hj
  have hw : W = A ++ x :: M ++ x :: B := by
    rw [← List.take_append_drop (j+1) W, h₃]
    simp [B, List.append_assoc]
  refine ⟨A, M, B, x, hw, ?_, ?_, ?_, ?_⟩
  · simp [A, Nat.min_eq_left hiW.le]
  · have hm : M.length = j-i-1 := by
      simp only [M, List.length_take, List.length_drop]
      omega
    omega
  · have hlen : A.length = i := by simp [A, Nat.min_eq_left hiW.le]
    have hm : M.length+1 = j-i := by
      simp only [M, List.length_take, List.length_drop]
      omega
    rw [hw, List.append_assoc, ← hlen, List.drop_append_length, hlen]
    rw [← hm]
    simpa only [List.length_cons] using
      (List.take_append_length (l₁ := x :: M) (l₂ := x :: B))
  · rw [h₁]
    simp [B, List.append_assoc]

theorem repeat_split_properties {K : ℕ} (W : List (Cell K)) (i j : ℕ)
    (rest : List (ℕ × ℕ)) (hr : repeats W = (i,j) :: rest)
    (hl : W.getLast? = W.head?)
    (hf : ∀ e ∈ pathEdges W, face e.1 e.2) :
    let c := (W.drop i).take (j-i)
    let R := W.take (i+1) ++ W.drop (j+1)
    closed c ∧ c.Nodup ∧ 2 ≤ c.length ∧
    (∀ x ∈ c, x ∈ W) ∧
    R.getLast? = R.head? ∧ (∀ e ∈ pathEdges R, face e.1 e.2) ∧
    (edges c ++ pathEdges R).Perm (pathEdges W) ∧
    R.length + c.length = W.length ∧ R ≠ [] := by
  obtain ⟨hij, hj, he, hn⟩ := first_repeat W i j rest hr
  obtain ⟨A, M, B, x, hw, hA, hM, hc, hR⟩ := split_at_repeat W i j hij hj he
  dsimp only
  rw [hc, hR]
  have hcEdges : pathEdges (x :: M ++ [x]) = edges (x :: M) :=
    pathEdges_concat (x :: M) x
  have hp := pathEdges_splice A M B x
  rw [hcEdges, ← hw] at hp
  have hfc : ∀ e ∈ edges (x :: M), face e.1 e.2 := by
    intro e he
    exact hf e (hp.mem_iff.mp (List.mem_append_left _ he))
  have hfr : ∀ e ∈ pathEdges (A ++ x :: B), face e.1 e.2 := by
    intro e he
    exact hf e (hp.mem_iff.mp (List.mem_append_right _ he))
  have hclosed : closed (x :: M) := (closed_iff_edges _).mpr hfc
  refine ⟨hclosed, ?_, closed_length hclosed (by simp), ?_, ?_, hfr, hp, ?_, ?_⟩
  · have hc' : (W.drop i).take (j-i) = (W.take j).drop i :=
      List.drop_take.symm
    rw [← hc, hc']
    exact hn.drop
  · intro y hy
    rw [hw]
    exact List.mem_append_left _ (List.mem_append_right _ hy)
  · obtain ⟨hh, ht⟩ := splice_endpoints A M B x
    rw [ht, hh, ← hw]
    exact hl
  · rw [hw]
    simp only [List.length_append, List.length_cons]
    omega
  · simp

theorem repeats_nil_short {K : ℕ} (W : List (Cell K))
    (hl : W.getLast? = W.head?) (hr : repeats W = []) : W.length ≤ 1 := by
  have hn : W.Nodup := by
    apply List.nodup_iff_getElem?_ne_getElem?.mpr
    intro i j hij hj he
    have he' : atCell W i = atCell W j := congrArg (fun z => z.getD default) he
    have hm := (mem_repeats W i j).mpr ⟨hij, hj, he'⟩
    simp [hr] at hm
  cases W using List.reverseRecOn with
  | nil => simp
  | append_singleton P x ih =>
    cases P with
    | nil => simp
    | cons a P =>
      have hx : x = a := by
        rw [List.getLast?_concat] at hl
        exact Option.some.inj hl
      have hm : a ∈ P ++ [x] := by simp [hx]
      exact ((List.nodup_cons.mp (by simpa only [List.cons_append] using hn)).1 hm).elim

end SFLean.Full.W.RTW021
