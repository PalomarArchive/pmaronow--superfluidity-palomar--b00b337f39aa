module

-- Reused proof work from RTW026.
public import SFLean.Full.Routes.Fix.Reuse.RTW026.CyclicSums
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace SFLean.Full.Routes.Fix.Reuse.RTW026

open SFLean.Full.Routes

theorem variation_cast (P : List Vertex) (i : Fin 3) :
    (variation P i : ℝ) =
      cyclicSum (fun u v => |(intCoord u i : ℝ) - (intCoord v i : ℝ)|) P := by
  simp [variation, cyclicSum, edges, Function.comp_def, Nat.cast_natAbs,
    Int.cast_abs, Int.cast_sub, abs_sub_comm]

theorem AreaVariationStatement_holds : SFLean.Full.Routes.AreaVariationStatement := by
  intro P _
  have h := cyclicSum_area_bound (fun u : Vertex => (intCoord u 0 : ℝ))
    (fun u : Vertex => (intCoord u 1 : ℝ)) P
  rw [← variation_cast P 0, ← variation_cast P 1] at h
  exact h

end SFLean.Full.Routes.Fix.Reuse.RTW026
