module

public import SFLean.W.RTW046.AreaData
public import SFLean.W.RTW046.Branches
public import SFLean.Full.Routes.NominalNodes

@[expose] public section

noncomputable section
namespace SFLean.Full.W.RTW046
open SFLean.Full.Routes

lemma translate_injective (x : Vertex) : Function.Injective (translate x) := by
  intro y z h
  apply vertex_ext
  intro i
  have hi := congrArg (fun v => intCoord v i) h
  simp only [SFLean.Full.Routes.translate, intCoord_ofInt] at hi
  omega

lemma polygon_as_two_branches (H : ℕ) (x : Vertex) (ω : AreaSeed H) :
    polygon H x ω =
      ((segment (H/64+H/64) (lowerBase H ω)).dropLast ++
        (segment (H/64+H/64) (upperBase H ω)).dropLast).map
          (translate (areaRoot H x ω)) := by
  have hj := areaBase_joins H ω
  have hlow : (segment (H/64+H/64) (lowerBase H ω)).dropLast =
      (segment (H/64) (areaBase H ω 0)).dropLast ++
        (segment (H/64) (areaBase H ω 1)).dropLast := by
    rw [lowerBase, segment_join _ _ _ hj.1,
      List.dropLast_append_of_ne_nil (by simp [Routes.segment])]
  have hupp : (segment (H/64+H/64) (upperBase H ω)).dropLast =
      (segment (H/64) (areaBase H ω 2)).dropLast ++
        (segment (H/64) (areaBase H ω 3)).dropLast := by
    rw [upperBase, segment_join _ _ _ hj.2.1,
      List.dropLast_append_of_ne_nil (by simp [Routes.segment])]
  have hfin : List.finRange 4 = [0,1,2,3] := by decide
  rw [hlow, hupp]
  simp [polygon, hfin, areaSegment, List.map_dropLast, List.map_append, List.append_assoc]

theorem AreaSimplicityStatement_holds : SFLean.Full.Routes.AreaSimplicityStatement := by
  intro H hH x ω
  have hn : 3 ≤ H/64+H/64 := by
    have hh : 16384 ≤ H := by simpa using hH
    omega
  have he := areaBase_endpoints H ω
  rw [polygon_as_two_branches]
  apply List.Nodup.map (translate_injective _)
  exact separated_loop_nodup (H/64+H/64) hn (lowerBase H ω) (upperBase H ω)
    (fun s _ => lowerBase_x H ω s) (fun s _ => upperBase_x H ω s)
    (lowerBase_y H ω) (upperBase_y H ω) he.1 he.2

end SFLean.Full.W.RTW046
