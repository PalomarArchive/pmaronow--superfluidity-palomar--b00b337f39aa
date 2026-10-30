module

public import SFLean.Full.Fix2.LTOR.ScaledAssembly

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.F2LTO020
open SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem acceptance_floor (c : Choices) (hc : PreparedV2 c) :
    (1 / 2 : ℝ) ≤
      1 - (surgeryRC c.toRouteChoice).Cacc * groupBase c.toGroupChoice := by
  have hr : RouteBounds c.toRouteChoice := hc.1.1.1.1
  rcases hr with ⟨_, _, _, _, hp1, _, _, _, hC, _, _, hCp, _⟩
  have ht : Real.exp (-usefulFraction c.toThermalChoice * c.M / 8) < c.pmax / 2 :=
    hc.1.1.2.2.1
  have hg : groupBase c.toGroupChoice ≤ c.pmax := by
    unfold groupBase
    linarith
  have hm := mul_le_mul_of_nonneg_left hg hC
  change (1 / 2 : ℝ) ≤ 1 - c.rc.Cacc * groupBase c.toGroupChoice
  linarith

theorem average_accepted_floor (c : Choices) (hc : PreparedV2 c)
    (p : SlabParams) (A : SurgeryAdapter p)
    (h : SFLean.SkeletonB.SurgeryPart2Holds (model A)
      (surgeryRC c.toRouteChoice) (groupBase c.toGroupChoice)) :
    ENNReal.ofReal (1 / 2 : ℝ) ≤
      ∫⁻ x, (model A).averageAccepted x Set.univ ∂(model A).μ :=
  (ENNReal.ofReal_le_ofReal (acceptance_floor c hc)).trans h.2

end SFLean.Full.W.F2LTO020
