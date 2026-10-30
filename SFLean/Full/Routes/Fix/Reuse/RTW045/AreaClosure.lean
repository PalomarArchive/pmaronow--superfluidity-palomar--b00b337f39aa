module

-- Reused proof work from RTW045.
public import SFLean.Full.Routes.NominalNodes
public import SFLean.Full.Routes.Fix.Reuse.RTW045.AreaBounds
public import Mathlib.Data.List.Flatten

@[expose] public section

noncomputable section

namespace SFLean.Full.Routes.Fix.Reuse.RTW045

open SFLean.Full.Routes

theorem translate_injective (r : Vertex) : Function.Injective (translate r) := by
  intro x y h
  apply vertex_ext
  intro i
  have hi := congrArg (fun v => intCoord v i) h
  change intCoord r i + intCoord x i = intCoord r i + intCoord y i at hi
  omega

theorem areaSegment_arc (H : ℕ) (x : Vertex) (ω : AreaSeed H) (b : Fin 4) :
    arc (areaSegment H x ω b) (anchor H x ω b) (anchor H x ω (b+1)) := by
  have h := arc_translate (areaRoot H x ω) (segment_arc (H/64) (areaBase H ω b))
  simpa only [areaBase_end, areaSegment, anchor] using h

theorem anchor_ne_next (H : ℕ) (x : Vertex) (ω : AreaSeed H) (b : Fin 4)
    (hn : 0 < H/64) : anchor H x ω b ≠ anchor H x ω (b+1) := by
  unfold anchor
  rw [← areaBase_end H ω b]
  exact (translate_injective _).ne (areaBase_distinct H ω b hn)

theorem polygon_eq (H : ℕ) (x : Vertex) (ω : AreaSeed H) :
    polygon H x ω = (areaSegment H x ω 0).dropLast ++
      (areaSegment H x ω 1).dropLast ++ (areaSegment H x ω 2).dropLast ++
      (areaSegment H x ω 3).dropLast := by
  change (_ ++ (_ ++ (_ ++ (_ ++ [])))) = _
  simp only [List.append_nil, List.append_assoc]
  rfl

theorem polygon_closed (H : ℕ) (x : Vertex) (ω : AreaSeed H) : closed (polygon H x ω) := by
  have h0 := areaSegment_arc H x ω 0
  have h1 := areaSegment_arc H x ω 1
  have h2 := areaSegment_arc H x ω 2
  have h3 := areaSegment_arc H x ω 3
  have hne (b : Fin 4) : areaSegment H x ω b ≠ [] := by
    intro he
    have hh := (areaSegment_arc H x ω b).2.1
    simp [he] at hh
  have h01 := arc_glue h0 h1
  have h012 := arc_glue h01 h2
  have h0123 := arc_glue h012 h3
  have hfull : arc ((areaSegment H x ω 0).dropLast ++
      (areaSegment H x ω 1).dropLast ++ (areaSegment H x ω 2).dropLast ++
      areaSegment H x ω 3) (anchor H x ω 0) (anchor H x ω 0) := by
    simpa only [List.dropLast_append_of_ne_nil (hne 1),
      List.dropLast_append_of_ne_nil (hne 2), show (3 : Fin 4) + 1 = 0 by decide] using h0123
  have hend : (areaSegment H x ω 3).dropLast ++ [anchor H x ω 0] =
      areaSegment H x ω 3 := List.dropLast_append_getLast? _ (by simp [h3.2.2])
  apply closed_of_arc (a := anchor H x ω 0)
  rw [polygon_eq]
  simpa only [List.append_assoc, hend] using hfull

theorem polygon_length (H : ℕ) (x : Vertex) (ω : AreaSeed H) :
    (polygon H x ω).length ≤ 20*(H/64) := by
  have hb (b : Fin 4) : (areaSegment H x ω b).dropLast.length ≤ 5*(H/64) := by
    simpa only [areaSegment, ← List.map_dropLast, List.length_map] using
      segment_dropLast_length (H/64) (areaBase H ω b) (areaBase_step_length H ω b)
  rw [polygon_eq]
  simp only [List.length_append]
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  have h3 := hb 3
  omega

theorem polygon_anchor_order (H : ℕ) (x : Vertex) (ω : AreaSeed H) (hn : 0 < H/64) :
    [anchor H x ω 0, anchor H x ω 1, anchor H x ω 2, anchor H x ω 3].Sublist
      (polygon H x ω) := by
  have hb (b : Fin 4) : [anchor H x ω b].Sublist (areaSegment H x ω b).dropLast := by
    rw [List.singleton_sublist]
    exact List.mem_of_mem_head? (by rw [arc_dropLast_head (areaSegment_arc H x ω b)
      (anchor_ne_next H x ω b hn)]; simp)
  rw [polygon_eq]
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using
    (((hb 0).append (hb 1)).append (hb 2)).append (hb 3)

theorem AreaClosureStatement_holds : SFLean.Full.Routes.AreaClosureStatement := by
  intro H hH x ω
  have hn : 0 < H/64 := by norm_num at hH; omega
  have ho := polygon_anchor_order H x ω hn
  refine ⟨polygon_closed H x ω, polygon_length H x ω, ?_, ho⟩
  intro b
  apply ho.subset
  fin_cases b <;> simp

end SFLean.Full.Routes.Fix.Reuse.RTW045
