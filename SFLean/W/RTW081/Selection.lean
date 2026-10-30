module

public import SFLean.W.RTW081.Components

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes

namespace SFLean.Full.W.RTW081

theorem cyclesAux_subset {K : ℕ} (n : ℕ) (W : List (Cell K)) :
    ∀ γ ∈ cyclesAux n W, cells γ ⊆ cells W := by
  induction n generalizing W with
  | zero => simp only [cyclesAux, List.not_mem_nil, false_implies, forall_const]
  | succ n ih =>
    intro γ hγ z hz
    simp only [cyclesAux] at hγ
    split at hγ
    · simp at hγ
    · rename_i i j rest he
      rcases List.mem_cons.mp hγ with rfl | hγ
      · exact List.mem_of_mem_drop (List.mem_of_mem_take hz)
      · have hm := ih _ γ hγ hz
        rcases List.mem_append.mp hm with hm | hm
        · exact List.mem_of_mem_take hm
        · exact List.mem_of_mem_drop hm

theorem cycles_subset {K : ℕ} {P γ : List (Cell K)} (hγ : γ ∈ cycles P) :
    cells γ ⊆ cells P := by
  intro z hz
  have hm := cyclesAux_subset P.length (P ++ P.take 1) γ hγ hz
  rcases List.mem_append.mp hm with hm | hm
  · exact hm
  · exact List.mem_of_mem_take hm

theorem selectArea_subset (P : List Vertex) : outputCells (selectArea P) ⊆ cells P := by
  unfold selectArea
  dsimp only
  split
  · rename_i hpos
    cases hf : (cycles P).find? (fun c => ∀ d ∈ cycles P, area d ≤ area c) with
    | none => simp [outputCells, cells]
    | some c =>
      simp only [Option.map_some]
      intro z hz
      have hzc : z ∈ c := by
        have hz' : z ∈ canonical c := by simpa only [outputCells, cells,
          Option.toList_some, List.flatten_cons, List.flatten_nil, List.append_nil,
          Set.mem_setOf_eq] using hz
        exact (List.mem_rotate).mp hz'
      exact cycles_subset (List.mem_of_find?_eq_some hf) hzc
  · simp [outputCells, cells]

end SFLean.Full.W.RTW081
