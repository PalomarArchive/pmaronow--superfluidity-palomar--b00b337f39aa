module

public import SFLean.W.RTW079.Walks

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes

namespace SFLean.Full.W.RTW079

theorem replace_arc (W U : List Vertex) (i j : ℕ) (hij : i ≤ j) (hj : j < W.length)
    (hW : W.IsChain face) (hU : U.IsChain face)
    (hhead : U.head? = some (atCell W i)) (hlast : U.getLast? = some (atCell W j)) :
    (W.take i ++ U ++ W.drop (j+1)).IsChain face ∧
      (W.take i ++ U ++ W.drop (j+1)).head? = W.head? ∧
      (W.take i ++ U ++ W.drop (j+1)).getLast? = W.getLast? := by
  have hi : i < W.length := lt_of_le_of_lt hij hj
  have htake : W.take (i+1) = W.take i ++ [atCell W i] := by
    simpa only [atCell_eq hi] using List.take_succ_eq_append_getElem hi
  have hdrop : W.drop j = [atCell W j] ++ W.drop (j+1) := by
    simpa only [atCell_eq hj, List.singleton_append] using List.drop_eq_getElem_cons hj
  have hp := (List.isChain_append.1 (htake ▸ hW.take (i+1))).2.2
  have hs := (List.isChain_append.1 (hdrop ▸ hW.drop j)).2.2
  have hleft : (W.take i ++ U).IsChain face := (hW.take i).append hU (by
    intro x hx y hy
    have hey : atCell W i = y := by simpa only [hhead, Option.mem_some_iff] using hy
    subst y
    exact hp x hx _ (by simp))
  have hUne : U ≠ [] := by intro h; simp [h] at hhead
  have hleftLast : (W.take i ++ U).getLast? = some (atCell W j) :=
    (List.getLast?_append_of_ne_nil _ hUne).trans hlast
  refine ⟨hleft.append (hW.drop (j+1)) ?_, ?_, ?_⟩
  · intro x hx y hy
    have hex : atCell W j = x := by simpa only [hleftLast, Option.mem_some_iff] using hx
    subst x
    exact hs _ (by simp) y hy
  · have horig := congrArg List.head? (List.take_append_drop i W)
    have hdi : (W.drop i).head? = some (atCell W i) := by
      rw [List.drop_eq_getElem_cons hi]
      simp only [List.head?_cons, atCell_eq hi]
    simp only [List.head?_append, hdi] at horig
    simpa only [List.head?_append, hhead, Option.or_some, Option.some_or] using horig
  · have htake' : (W.take (j+1)).getLast? = some (atCell W j) := by
      rw [List.take_succ_eq_append_getElem hj]
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, atCell_eq hj]
    have horig := congrArg List.getLast? (List.take_append_drop (j+1) W)
    simp only [List.getLast?_append, htake'] at horig
    simpa only [List.getLast?_append, hlast, Option.some_or] using horig

theorem bad_first {B : Set Vertex} {W : List Vertex} {k : ℕ} {ks : List ℕ}
    (h : badIndices B W = k :: ks) :
    k < W.length ∧ atCell W k ∈ B ∧ ∀ i < k, atCell W i ∉ B := by
  have hkmem : k ∈ badIndices B W := by rw [h]; simp
  have hk : k < W.length ∧ atCell W k ∈ B := by
    simpa only [badIndices, List.mem_filter, List.mem_range, decide_eq_true_eq] using hkmem
  refine ⟨hk.1, hk.2, ?_⟩
  intro i hik hiB
  have hi : i ∈ badIndices B W := by
    simp only [badIndices, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨by omega, hiB⟩
  have hsort : (badIndices B W).Pairwise (· ≤ ·) :=
    (List.pairwise_lt_range.imp (fun h => Nat.le_of_lt h)).filter _
  rw [h] at hi hsort
  rcases List.mem_cons.1 hi with rfl | hi
  · omega
  · have hki := (List.pairwise_cons.1 hsort).1 i hi
    omega

theorem last_visit {W : List Vertex} {C : Set Vertex} {k : ℕ}
    (hk : k < W.length) (hkC : atCell W k ∈ C) :
    let j := ((List.range W.length).filter fun l => atCell W l ∈ C).getLast?.getD k
    k ≤ j ∧ j < W.length ∧ atCell W j ∈ C ∧
      ∀ i, j < i → i < W.length → atCell W i ∉ C := by
  let L := (List.range W.length).filter fun l => atCell W l ∈ C
  have hkmem : k ∈ L := by simp only [L, List.mem_filter, List.mem_range, decide_eq_true_eq]; exact ⟨hk, hkC⟩
  have hne : L ≠ [] := List.ne_nil_of_mem hkmem
  have hlast : L.getLast? = some (L.getLast hne) := List.getLast?_eq_some_getLast hne
  change k ≤ L.getLast?.getD k ∧ L.getLast?.getD k < W.length ∧
    atCell W (L.getLast?.getD k) ∈ C ∧ _
  rw [hlast]
  simp only [Option.getD_some]
  have hmem : L.getLast hne ∈ L := List.getLast_mem hne
  have hm : L.getLast hne < W.length ∧ atCell W (L.getLast hne) ∈ C := by
    simpa only [L, List.mem_filter, List.mem_range, decide_eq_true_eq] using hmem
  have hsort : L.Pairwise (· ≤ ·) :=
    (List.pairwise_lt_range.imp (fun h => Nat.le_of_lt h)).filter _
  refine ⟨hsort.rel_getLast hkmem, hm.1, hm.2, ?_⟩
  intro i hji hi hiC
  have himem : i ∈ L := by
    simp only [L, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨hi, hiC⟩
  have hij := hsort.rel_getLast himem
  omega

end SFLean.Full.W.RTW079
