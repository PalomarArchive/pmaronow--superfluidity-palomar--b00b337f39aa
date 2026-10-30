module

-- Reused proof work from RTW105.
public import SFLean.Full.Routes.Fix.Reuse.RTW105.Walks

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes

namespace SFLean.Full.Routes.Fix.Reuse.RTW105

theorem areaBase_end (H : ℕ) (ω : AreaSeed H) (b : Fin 4) :
    areaBase H ω b (H/64) = areaBase H ω (b+1) 0 := by
  fin_cases b <;> apply vertex_ext <;> intro i <;> fin_cases i <;>
    simp [areaBase, perturb, position] <;> omega

theorem areaSegment_spec (H : ℕ) (x : Vertex) (ω : AreaSeed H) (b : Fin 4) :
    (areaSegment H x ω b).IsChain face ∧
      (areaSegment H x ω b).head? = some (anchor H x ω b) ∧
      (areaSegment H x ω b).getLast? = some (anchor H x ω (b+1)) := by
  have h := segment_spec (H/64) (areaBase H ω b)
  refine ⟨List.isChain_map_of_isChain (translate (areaRoot H x ω))
    (fun _ _ hxy => translate_face _ hxy) h.1, ?_, ?_⟩
  · simpa only [areaSegment, List.head?_map, h.2.1, Option.map_some, anchor]
  · simpa only [areaSegment, List.getLast?_map, h.2.2, Option.map_some, areaBase_end, anchor]

theorem anchor_ne_next (H : ℕ) (hH : 2^14 ≤ H) (x : Vertex)
    (ω : AreaSeed H) (b : Fin 4) : anchor H x ω b ≠ anchor H x ω (b+1) := by
  have hn : 0 < H/64 := by omega
  have hn' : (0:ℤ) < (H/64:ℕ) := by exact_mod_cast hn
  intro he
  have hi := congrArg (fun z => intCoord z 0) he
  fin_cases b <;> simp [anchor, translate, areaBase, perturb, position] at hi <;> omega

theorem head_mem_dropLast {P : List Vertex} {a b : Vertex}
    (ha : P.head? = some a) (hb : P.getLast? = some b) (hab : a ≠ b) :
    a ∈ P.dropLast := by
  obtain ⟨v, rfl⟩ := List.head?_eq_some_iff.mp ha
  cases v with
  | nil => simp at hb; exact (hab hb).elim
  | cons c v => simp

theorem anchor_mem_polygon (H : ℕ) (hH : 2^14 ≤ H) (x : Vertex)
    (ω : AreaSeed H) (b : Fin 4) : anchor H x ω b ∈ polygon H x ω := by
  apply List.mem_flatMap.mpr
  refine ⟨b, by simp, ?_⟩
  have h := areaSegment_spec H x ω b
  exact head_mem_dropLast h.2.1 h.2.2 (anchor_ne_next H hH x ω b)

theorem segment_cells_subset (H : ℕ) (hH : 2^14 ≤ H) (x : Vertex)
    (ω : AreaSeed H) (b : Fin 4) :
    cells (areaSegment H x ω b) ⊆ cells (polygon H x ω) := by
  intro z hz
  obtain ⟨u, hu⟩ := List.getLast?_eq_some_iff.mp (areaSegment_spec H x ω b).2.2
  change z ∈ areaSegment H x ω b at hz
  rw [hu, List.mem_append, List.mem_singleton] at hz
  rcases hz with hz | rfl
  · apply List.mem_flatMap.mpr
    refine ⟨b, by simp, ?_⟩
    simpa [hu] using hz
  · exact anchor_mem_polygon H hH x ω (b+1)

theorem met_component {B : Set Vertex} {P : List Vertex} {z : Vertex}
    (hz : z ∈ cells P) (hzB : z ∈ B) : component 1 B z ∈ metComponents B P := by
  simp only [metComponents, List.mem_toFinset, List.mem_map, List.mem_filter]
  exact ⟨z, ⟨hz, by simpa using hzB⟩, rfl⟩

theorem suffix_bad_original {B : Set Vertex} {W P : List Vertex}
    (h : ∃ i ≤ P.length, ∃ G : List Vertex, cells G ⊆ Bᶜ ∧ W = G ++ P.drop i) :
    ∀ z ∈ cells W, z ∈ B → z ∈ cells P := by
  obtain ⟨i, _, G, hG, rfl⟩ := h
  intro z hz hzB
  rcases List.mem_append.mp hz with hz | hz
  · exact (hG hz hzB).elim
  · exact List.mem_of_mem_drop hz

end SFLean.Full.Routes.Fix.Reuse.RTW105
