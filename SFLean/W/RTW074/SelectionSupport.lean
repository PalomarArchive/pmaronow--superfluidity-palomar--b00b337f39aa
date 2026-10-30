module

public import SFLean.W.RTW074.ComponentFacts

@[expose] public section

noncomputable section
open scoped Classical

namespace SFLean.Full.W.RTW074
open SFLean.Full.Routes

theorem cyclesAux_support {K : ℕ} (n : ℕ) (W : List (Cell K))
    {c : List (Cell K)} (hc : c ∈ cyclesAux n W) : cells c ⊆ cells W := by
  induction n generalizing W with
  | zero => simp only [cyclesAux, List.not_mem_nil] at hc
  | succ n ih =>
    cases hr : repeats W with
    | nil => simp only [cyclesAux, hr, List.not_mem_nil] at hc
    | cons p ps =>
      obtain ⟨i, j⟩ := p
      simp only [cyclesAux, hr, List.mem_cons] at hc
      rcases hc with rfl | hc
      · intro z hz
        exact List.mem_of_mem_drop (List.mem_of_mem_take hz)
      · intro z hz
        have hz' := ih _ hc hz
        rcases List.mem_append.mp hz' with ht | hd
        · exact List.mem_of_mem_take ht
        · exact List.mem_of_mem_drop hd

theorem cycles_support {K : ℕ} {W c : List (Cell K)} (hc : c ∈ cycles W) :
    cells c ⊆ cells W := by
  intro z hz
  have hz' := cyclesAux_support W.length (W ++ W.take 1) hc hz
  rcases List.mem_append.mp hz' with hw | ht
  · exact hw
  · exact List.mem_of_mem_take ht

theorem canonical_support {K : ℕ} (W : List (Cell K)) :
    cells (canonical W) = cells W := by
  ext z
  simp only [cells, canonical, List.mem_rotate]

theorem selectWinding_support {K : ℕ} (W : List (Cell K)) :
    outputCells (selectWinding K W) ⊆ cells W := by
  unfold selectWinding
  cases hf : (cycles W).find? (fun c => decide (0 < homology c 0)) with
  | none => simp only [Option.map_none, outputCells, Option.toList_none, List.flatten_nil,
      cells, List.not_mem_nil, Set.setOf_false, Set.empty_subset]
  | some c =>
    simp only [Option.map_some, outputCells, Option.toList_some, List.flatten_cons,
      List.flatten_nil, List.append_nil]
    rw [canonical_support]
    exact cycles_support (List.mem_of_find?_eq_some hf)

theorem windingRouter_support_of_reject {K : ℕ} {ω : WindingSeed K}
    {B : Set (Cell K)} (h : ¬ windingPass K B ω) :
    outputCells (windingRouter K B ω) ⊆ explored B (winding K ω) := by
  unfold windingRouter
  simp only [windingPass] at h
  simp [h, outputCells, cells]

end SFLean.Full.W.RTW074
