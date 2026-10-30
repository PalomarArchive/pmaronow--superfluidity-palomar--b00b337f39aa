module

-- Reused proof work from RTW048.
public import SFLean.Full.Routes.Fix.Reuse.RTW048.PolygonCalculus
public import SFLean.Full.Routes.Fix.Reuse.RTW048.Bounds
public import SFLean.Full.Routes.NominalNodes

@[expose] public section

noncomputable section
open scoped BigOperators
namespace SFLean.Full.Routes.Fix.Reuse.RTW048
open SFLean.Full.Routes

theorem areaBase_next (H : ℕ) (ω : AreaSeed H) (b : Fin 4) :
    areaBase H ω b (H/64) = areaBase H ω (b+1) 0 := by
  fin_cases b <;> apply vertex_ext <;> intro i <;> fin_cases i <;>
    norm_num [areaBase] <;> ring

theorem areaSegment_data (H : ℕ) (x : Vertex) (ω : AreaSeed H) (b : Fin 4) :
    areaSegment H x ω b ≠ [] ∧
      (areaSegment H x ω b).headD (anchor H x ω b) = anchor H x ω b ∧
      (areaSegment H x ω b).getLastD (anchor H x ω b) = anchor H x ω (b+1) := by
  refine ⟨by simp [areaSegment], ?_, ?_⟩
  · simp only [areaSegment, anchor, List.headD_map, segment_head]
  · simp only [areaSegment, anchor, List.getLastD_map, segment_last, areaBase_next]

theorem polygon_four (H : ℕ) (x : Vertex) (ω : AreaSeed H) :
    polygon H x ω = (areaSegment H x ω 0).dropLast ++
      (areaSegment H x ω 1).dropLast ++ (areaSegment H x ω 2).dropLast ++
        (areaSegment H x ω 3).dropLast := by
  simp only [polygon, show List.finRange 4 = [0,1,2,3] from rfl,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

theorem polygon_sum (H : ℕ) (x : Vertex) (ω : AreaSeed H) :
    area (polygon H x ω) =
      lineSum areaEdge (anchor H x ω 0) (areaSegment H x ω 0) +
      lineSum areaEdge (anchor H x ω 1) (areaSegment H x ω 1) +
      lineSum areaEdge (anchor H x ω 2) (areaSegment H x ω 2) +
      lineSum areaEdge (anchor H x ω 3) (areaSegment H x ω 3) := by
  rw [polygon_four]
  apply area_four
  · exact areaSegment_data H x ω 0
  · exact areaSegment_data H x ω 1
  · exact areaSegment_data H x ω 2
  · exact areaSegment_data H x ω 3

theorem areaSegment_sum (H : ℕ) (x : Vertex) (ω : AreaSeed H) (b : Fin 4) :
    lineSum areaEdge (anchor H x ω b) (areaSegment H x ω b) =
      (intCoord (areaBase H ω b (H/64)) 0 : ℝ) *
          intCoord (areaBase H ω b (H/64)) 1 -
        (intCoord (areaBase H ω b 0) 0 : ℝ) * intCoord (areaBase H ω b 0) 1 -
        (∑ s ∈ Finset.range (H/64), (intCoord (areaBase H ω b s) 1 : ℝ) *
          ((intCoord (areaBase H ω b (s+1)) 0 : ℝ) -
            (intCoord (areaBase H ω b s) 0 : ℝ))) +
        (intCoord (areaRoot H x ω) 0 : ℝ) *
          ((intCoord (areaBase H ω b (H/64)) 1 : ℝ) -
            (intCoord (areaBase H ω b 0) 1 : ℝ)) := by
  unfold areaSegment anchor
  rw [lineSum_translate, segment_last, segment_flux]

theorem polygon_area_formula (H : ℕ) (x : Vertex) (ω : AreaSeed H) :
    area (polygon H x ω) = 4 * (H/64 : ℕ)^2 -
      (∑ s ∈ Finset.range (H/64), (perturb (H/64) (ω.2 0) 0 s : ℝ)) -
      (∑ s ∈ Finset.range (H/64), (perturb (H/64) (ω.2 1) 0 s : ℝ)) +
      (∑ s ∈ Finset.range (H/64), (perturb (H/64) (ω.2 2) 0 s : ℝ)) +
      (∑ s ∈ Finset.range (H/64), (perturb (H/64) (ω.2 3) 0 s : ℝ)) := by
  rw [polygon_sum]
  simp only [areaSegment_sum]
  norm_num [areaBase]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hc : (((H : ℤ) / 64 : ℤ) : ℝ) = ((H/64 : ℕ) : ℝ) := by
    change (((H/64 : ℕ) : ℤ) : ℝ) = ((H/64 : ℕ) : ℝ)
    exact Int.cast_natCast _
  rw [hc]
  ring

theorem AreaNominalAreaStatement_holds : SFLean.Full.Routes.AreaNominalAreaStatement := by
  intro H _ x ω
  rw [polygon_area_formula]
  have h0 := (abs_le.mp (sum_perturb_bound (H/64) (ω.2 0) 0)).2
  have h1 := (abs_le.mp (sum_perturb_bound (H/64) (ω.2 1) 0)).2
  have h2 := (abs_le.mp (sum_perturb_bound (H/64) (ω.2 2) 0)).1
  have h3 := (abs_le.mp (sum_perturb_bound (H/64) (ω.2 3) 0)).1
  linarith

end SFLean.Full.Routes.Fix.Reuse.RTW048
