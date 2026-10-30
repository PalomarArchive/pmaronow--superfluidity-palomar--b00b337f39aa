module

public import SFLean.Full.Contrib.AFC.MomentGlue
public import SFLean.Full.Contrib.AFC.DriftGlue
public import SFLean.W.AFC.Payment
public import SFLean.Full.Contrib.SUPT.Residuals

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.AFC
open SFLean.Full.Thermal.Slab SFLean.Full.W.AFC

theorem freeCutoff_of_leaves
    (hInterval : IntervalDiameterLawStatement)
    (hHalf : HalfMotionLawStatement)
    (hIndependence : MeshIndependenceLeafStatement)
    (hMean : MeshMeanFromIntervalsStatement)
    (hPower : MeshPowerFromIntervalsStatement)
    (hWord : CenteredWordStatement)
    (hCount : RepeatedWordCountStatement)
    (hMaximum : MarginMaximumStatement)
    (hAverage : MarginMeanStatement)
    (hWindows : MarginWindowsStatement)
    (hDrift : DriftThresholdStatement)
    (hPin : PinRegularStatement)
    (hTwoPin : TwoPinRegularStatement) : SFLean.Full.Contrib.SUPT.FreeCutoffStatement := by
  intro s hs
  let s' := SFLean.Full.Contrib.SUPT.spatial s
  have hr : spatialRanges s' := baseSpatial_ranges hs
  have hbudget : regularityBudget s' := hs.2.1
  have hmean : MeshMeanBoundStatement s' :=
    hMean hInterval s' hr hbudget CubicIntegrabilityStatement_holds
  have hcenter : MeshCenteredUniformStatement s' :=
    meshCenteredUniform_of_words hWord hCount hIndependence
      (hPower hInterval MotionPowerStatement_holds) s'
  have hm : ∀ j : Fin 3, MarginTestTailStatement s' j := by
    intro j
    fin_cases j
    · exact hMaximum hInterval GaussianMaximumStatement_holds s' hr
    · exact hAverage s' hr hbudget hmean hcenter
    · exact hWindows hInterval GaussianMaximumStatement_holds s' hr
  exact freeCutoffs_assembly s'
    (freeMotion_from_tests s' (cutoffTests_of_margins s' hr hm))
    (bridgeCutoff_from_pinning s' hr hm DiameterPaymentStatement_holds hDrift hPin)
    (twoLegCutoff_from_pinning s' hr hm DiameterPaymentStatement_holds hDrift hTwoPin hHalf)
    (confinement_from_halfMotion hHalf)

end SFLean.Full.Contrib.AFC
