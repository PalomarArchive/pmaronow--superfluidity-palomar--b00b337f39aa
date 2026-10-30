module

public import SFLean.W.RTW074.PathChoice

@[expose] public section

noncomputable section
open scoped Classical

namespace SFLean.Full.W.RTW074
open SFLean.Full.Routes

theorem first_bad_spec {B : Set Vertex} {W : List Vertex} {k : ℕ} {ks : List ℕ}
    (h : badIndices B W = k :: ks) :
    k < W.length ∧ atCell W k ∈ B ∧ ∀ i < k, atCell W i ∉ B := by
  have hk : k ∈ badIndices B W := by rw [h]; exact .head _
  have hk' : k < W.length ∧ atCell W k ∈ B := by
    simpa only [badIndices, List.mem_filter, List.mem_range, decide_eq_true_eq] using hk
  refine ⟨hk'.1, hk'.2, ?_⟩
  intro i hik hiB
  have hi : i ∈ badIndices B W := by
    simp only [badIndices, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨hik.trans hk'.1, hiB⟩
  have hsort : (badIndices B W).Pairwise (· ≤ ·) := List.pairwise_le_range.filter _
  have hki : k ≤ i := by simpa only [h, List.head_cons] using hsort.rel_head hi
  omega

theorem filtered_last_spec (n : ℕ) (p : ℕ → Bool) (k : ℕ)
    (hk : k ∈ (List.range n).filter p) :
    let L := (List.range n).filter p
    let j := L.getLast?.getD k
    j ∈ L ∧ ∀ i ∈ L, i ≤ j := by
  dsimp only
  have hne := List.ne_nil_of_mem hk
  rw [List.getLast?_eq_some_getLast hne, Option.getD_some]
  refine ⟨List.getLast_mem hne, ?_⟩
  intro i hi
  exact (List.pairwise_le_range.filter p).rel_getLast hi

end SFLean.Full.W.RTW074
