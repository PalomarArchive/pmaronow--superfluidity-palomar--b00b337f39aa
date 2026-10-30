module

public import SFLean.Full.Defs.Paths.LiftNodes
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace SFLean.Full.W.PATH015

open SFLean.Full.Defs.Paths

/-- The real representative in any fundamental half-open interval is Borel measurable. -/
theorem intervalRepresentative_measurable (L : Length) (a : ℝ) :
    Measurable (fun z : AddCircle L.val =>
      (QuotientAddGroup.equivIcoMod L.property a z).val) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  exact measurable_subtype_coe.comp (AddCircle.measurableEquivIco L.val a).measurable

theorem DyadicDisplacementMeasurableStatement_holds :
    SFLean.Full.Defs.Paths.DyadicDisplacementMeasurableStatement := by
  intro L m
  unfold dyadicDisplacement
  apply (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp
  apply Measurable.of_eval
  intro c
  apply Finset.measurable_sum
  intro k hk
  apply (intervalRepresentative_measurable L (-(L.val / 2))).comp
  exact ((measurable_pi_apply c).comp (ContinuousMap.measurable_eval (meshTime m (k + 1)))).sub
    ((measurable_pi_apply c).comp (ContinuousMap.measurable_eval (meshTime m k)))

end SFLean.Full.W.PATH015
