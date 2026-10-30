module

-- Reused proof work from RTW077.
public import SFLean.Full.Routes.RouterNodes

@[expose] public section

noncomputable section

open scoped Classical

namespace SFLean.Full.Routes.Fix.Reuse.RTW077

open SFLean.Full.Routes

theorem axisTail_length (x : Vertex) (i : Fin 3) (d : ℤ) :
    (axisTail x i d).length = d.natAbs := by
  simp [axisTail]

theorem refine_start_mem_dropLast (x y : Vertex)
    (hne : intCoord y 0 - intCoord x 0 ≠ 0) : x ∈ (refine x y).dropLast := by
  have hlen : 0 < (axisTail x 0 (intCoord y 0 - intCoord x 0)).length := by
    rw [axisTail_length]
    exact Int.natAbs_pos.mpr hne
  let T := axisTail x 0 (intCoord y 0 - intCoord x 0) ++
    axisTail (ofInt ![intCoord y 0, intCoord x 1, intCoord x 2]) 1
      (intCoord y 1 - intCoord x 1) ++
    axisTail (ofInt ![intCoord y 0, intCoord y 1, intCoord x 2]) 2
      (intCoord y 2 - intCoord x 2)
  have hT : T ≠ [] := by
    intro he
    have he' := congrArg List.length he
    simp only [T, List.length_append, List.length_nil] at he'
    omega
  change x ∈ (x :: T).dropLast
  rw [List.dropLast_cons_of_ne_nil hT]
  exact List.mem_cons_self

theorem segment_start_mem_dropLast (n : ℕ) (b : ℕ → Vertex) (hn : 0 < n)
    (hne : intCoord (b 1) 0 - intCoord (b 0) 0 ≠ 0) :
    b 0 ∈ (Routes.segment n b).dropLast := by
  simp only [Routes.segment, List.dropLast_append_cons, List.dropLast_singleton,
    List.append_nil]
  apply List.mem_flatMap.mpr
  exact ⟨0, List.mem_range.mpr hn, refine_start_mem_dropLast _ _ hne⟩

theorem areaBase_first_step_ne (H : ℕ) (ω : AreaSeed H) (b : Fin 4) :
    intCoord (areaBase H ω b 1) 0 - intCoord (areaBase H ω b 0) 0 ≠ 0 := by
  fin_cases b <;> simp [areaBase, intCoord, ofInt]

theorem areaBase_last_anchor (H : ℕ) (ω : AreaSeed H) (b : Fin 4) :
    areaBase H ω b (H / 64) = areaBase H ω (b + 1) 0 := by
  fin_cases b <;> simp [areaBase, perturb, position, ofInt] <;>
    congr 1 <;> ext i <;> fin_cases i <;> simp <;> ring

theorem areaSegment_mem_or_last (H : ℕ) (x : Vertex) (ω : AreaSeed H) (b : Fin 4)
    (z : Vertex) (hz : z ∈ areaSegment H x ω b) :
    z ∈ (areaSegment H x ω b).dropLast ∨
      z = translate (areaRoot H x ω) (areaBase H ω b (H / 64)) := by
  simpa [areaSegment, Routes.segment, List.map_append, List.dropLast_append_cons] using hz

theorem anchor_mem_polygon (H : ℕ) (hn : 0 < H / 64) (x : Vertex)
    (ω : AreaSeed H) (b : Fin 4) : anchor H x ω b ∈ polygon H x ω := by
  apply List.mem_flatMap.mpr
  refine ⟨b, List.mem_finRange b, ?_⟩
  rw [areaSegment, ← List.map_dropLast]
  exact List.mem_map.mpr ⟨areaBase H ω b 0,
    segment_start_mem_dropLast _ _ hn (areaBase_first_step_ne H ω b), rfl⟩

theorem areaSegment_cells_subset_polygon (H : ℕ) (hn : 0 < H / 64) (x : Vertex)
    (ω : AreaSeed H) (b : Fin 4) :
    cells (areaSegment H x ω b) ⊆ cells (polygon H x ω) := by
  intro z hz
  rcases areaSegment_mem_or_last H x ω b z hz with hz | rfl
  · exact List.mem_flatMap.mpr ⟨b, List.mem_finRange b, hz⟩
  · rw [areaBase_last_anchor]
    exact anchor_mem_polygon H hn x ω (b + 1)

theorem areaSegment_component_finite (H : ℕ) (hn : 0 < H / 64) (x : Vertex)
    (B : Set Vertex) (ω : AreaSeed H) (hpass : areaPass H x B ω)
    (b : Fin 4) (y : Vertex) (hy : y ∈ areaSegment H x ω b) (hbad : y ∈ B) :
    (component 1 B y).Finite := by
  apply hpass.1.1
  apply List.mem_toFinset.mpr
  apply List.mem_map.mpr
  refine ⟨y, List.mem_filter.mpr ?_, rfl⟩
  exact ⟨areaSegment_cells_subset_polygon H hn x ω b hy, by simpa using hbad⟩

end SFLean.Full.Routes.Fix.Reuse.RTW077
