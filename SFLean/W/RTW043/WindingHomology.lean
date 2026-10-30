module

public import SFLean.Full.Routes.NominalNodes
public import SFLean.W.RTW043.Projection

@[expose] public section

noncomputable section

namespace SFLean.Full.W.RTW043

open SFLean.Full.Routes

theorem winding_endpoint_delta (K : ℕ) (ω : WindingSeed K) (i : Fin 3) :
    intCoord (windingBase K ω K) i - intCoord (windingBase K ω 0) i =
      if i = 0 then (K : ℤ) else 0 := by
  fin_cases i <;> simp [windingBase, intCoord, ofInt, position]

theorem winding_endpoint_project (K : ℕ) (ω : WindingSeed K) :
    project K (windingBase K ω K) = project K (windingBase K ω 0) := by
  apply congrArg Cell.mk
  funext i
  have hd := winding_endpoint_delta K ω i
  have he : intCoord (windingBase K ω K) i = intCoord (windingBase K ω 0) i +
      (if i = 0 then (K : ℤ) else 0) := by omega
  rw [he, Int.cast_add]
  by_cases hi : i = 0 <;> simp [hi]

theorem WindingHomologyStatement_holds : SFLean.Full.Routes.WindingHomologyStatement := by
  intro K hK ω i
  have hpath := segment_path K (windingBase K ω)
  have hs := projection_sum K (by omega) (windingLift K ω)
    (windingBase K ω 0) (windingBase K ω K) hpath.1 hpath.2.1 hpath.2.2
    (winding_endpoint_project K ω) i
  change homology ((windingLift K ω).dropLast.map (project K)) i = _
  unfold homology
  rw [ite_eq_right (by omega : K ≠ 0), hs, winding_endpoint_delta]
  have hK0 : (K : ℤ) ≠ 0 := by omega
  by_cases hi : i = 0
  · simp only [ite_eq_left hi]
    exact Int.ediv_self hK0
  · simp [hi]

end SFLean.Full.W.RTW043
