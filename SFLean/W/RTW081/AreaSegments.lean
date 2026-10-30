module

public import SFLean.W.RTW081.Refinement

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes

namespace SFLean.Full.W.RTW081

theorem translate_face (t : Vertex) {u v : Vertex} (h : face u v) :
    face (translate t u) (translate t v) := by
  obtain ⟨i, hi, hrest⟩ := (face_dictionary u v).mp h
  simp only [coordinate_apply] at hi hrest
  apply (face_dictionary _ _).mpr
  refine ⟨i, ?_, ?_⟩
  · rw [coordinate_apply, coordinate_apply]
    simpa only [Routes.translate, intCoord_ofInt, add_sub_add_left_eq_sub] using hi
  · intro j hj
    rw [coordinate_apply, coordinate_apply]
    simpa only [Routes.translate, intCoord_ofInt] using
      congrArg (fun z => intCoord t j + z) (hrest j hj)

theorem arc_translate (t : Vertex) {a b : Vertex} {W : List Vertex}
    (h : arcData a b W) : arcData (translate t a) (translate t b) (W.map (translate t)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.isChain_map]
    exact h.1.imp fun _ _ h => translate_face t h
  · simp only [List.head?_map, h.2.1, Option.map_some]
  · simp only [List.getLast?_map, h.2.2, Option.map_some]

theorem perturb_zero (n : ℕ) (ω : Noise) (j : Fin 2) : perturb n ω j 0 = 0 := by
  simp [perturb, position]

theorem perturb_end (n : ℕ) (ω : Noise) (j : Fin 2) : perturb n ω j n = 0 := by
  simp [perturb, position]

theorem areaBase_turn (H : ℕ) (ω : AreaSeed H) (b : Fin 4) :
    areaBase H ω b (H/64) = areaBase H ω (b+1) 0 := by
  apply coordinateEquiv.injective
  funext i
  simp only [coordinate_apply]
  fin_cases b <;> fin_cases i <;>
    norm_num [areaBase, intCoord_ofInt, perturb_zero, perturb_end] <;> ring

theorem areaSegment_spec (H : ℕ) (x : Vertex) (ω : AreaSeed H) (b : Fin 4) :
    arcData (anchor H x ω b) (anchor H x ω (b+1)) (areaSegment H x ω b) := by
  have h := arc_translate (areaRoot H x ω) (segment_spec (H/64) (areaBase H ω b))
  simpa only [areaSegment, anchor, areaBase_turn] using h

theorem anchor_ne_next {H : ℕ} (hH : 0 < H/64) (x : Vertex) (ω : AreaSeed H) (b : Fin 4) :
    anchor H x ω b ≠ anchor H x ω (b+1) := by
  intro he
  have hn : (0 : ℤ) < (H/64 : ℕ) := by exact_mod_cast hH
  have h0 := congrArg (fun z => intCoord z 0) he
  fin_cases b <;>
    norm_num [anchor, Routes.translate, intCoord_ofInt, areaBase, perturb_zero] at h0 <;> omega

theorem arc_head_mem_dropLast {a b : Vertex} {W : List Vertex}
    (h : arcData a b W) (hne : a ≠ b) : a ∈ W.dropLast := by
  obtain ⟨L, rfl⟩ := List.head?_eq_some_iff.mp h.2.1
  cases L with
  | nil => exact (hne (Option.some.inj h.2.2)).elim
  | cons z L => simp

theorem anchor_mem_polygon {H : ℕ} (hH : 0 < H/64) (x : Vertex) (ω : AreaSeed H) (b : Fin 4) :
    anchor H x ω b ∈ polygon H x ω := by
  apply List.mem_flatMap.mpr
  exact ⟨b, List.mem_finRange b, arc_head_mem_dropLast (areaSegment_spec H x ω b)
    (anchor_ne_next hH x ω b)⟩

theorem areaSegment_subset {H : ℕ} (hH : 0 < H/64) (x : Vertex) (ω : AreaSeed H) (b : Fin 4) :
    cells (areaSegment H x ω b) ⊆ cells (polygon H x ω) := by
  intro z hz
  have h := areaSegment_spec H x ω b
  have hsplit := List.dropLast_append_getLast? (anchor H x ω (b+1)) h.2.2
  rw [← hsplit] at hz
  rcases List.mem_append.mp hz with hz | hz
  · exact List.mem_flatMap.mpr ⟨b, List.mem_finRange b, hz⟩
  · have he : z = anchor H x ω (b+1) := List.mem_singleton.mp hz
    exact he ▸ anchor_mem_polygon hH x ω (b+1)

theorem areaCorrected_local {H : ℕ} (hH : 0 < H/64) (x : Vertex) (ω : AreaSeed H)
    {B B' : Set Vertex} (heq : metComponents B (polygon H x ω) = metComponents B' (polygon H x ω))
    (hpass : areaPass H x B ω) :
    areaCorrected H x B ω = areaCorrected H x B' ω ∧
      ∀ z ∈ areaCorrected H x B ω, supported B (polygon H x ω) z := by
  have hdetour : ∀ b : Fin 4,
      detour B (areaSegment H x ω b) = detour B' (areaSegment H x ω b) ∧
      ∀ z ∈ detour B (areaSegment H x ω b), supported B (polygon H x ω) z := by
    intro b
    have hs := areaSegment_spec H x ω b
    have hext : ∀ C ∈ metComponents B (polygon H x ω),
        anchor H x ω b ∈ exterior C ∧ anchor H x ω (b+1) ∈ exterior C := by
      intro C hC
      exact ⟨by simpa only [fill, Set.mem_compl_iff, not_not] using hpass.2 C hC b,
        by simpa only [fill, Set.mem_compl_iff, not_not] using hpass.2 C hC (b+1)⟩
    exact detour_local heq hpass.1.1 hext ⟨hs.1, hs.2.1, hs.2.2,
      fun z hz => Or.inl (areaSegment_subset hH x ω b hz)⟩
  constructor
  · unfold areaCorrected
    congr 1
    funext b
    rw [(hdetour b).1]
  · intro z hz
    obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp hz
    exact (hdetour b).2 z (List.mem_of_mem_dropLast hb)

end SFLean.Full.W.RTW081
