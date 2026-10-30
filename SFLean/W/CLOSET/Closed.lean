module

public import SFLean.Full.Contrib.AFC.Close
public import SFLean.W.AFC01.Interval
public import SFLean.W.AFC02.HalfMotion
public import SFLean.W.AFC03.Mesh
public import SFLean.W.AFC04.MeshMean
public import SFLean.W.AFC05.Power
public import SFLean.W.AFC06.Centered
public import SFLean.W.AFC07.Count
public import SFLean.W.AFC08.Maximum
public import SFLean.W.AFC09.Mean
public import SFLean.W.AFC10.MarginWindows
public import SFLean.W.AFC11.Drift
public import SFLean.W.AFC12.PinRegular
public import SFLean.W.AFC13.TwoPin
public import SFLean.W.ASLB.Close
public import SFLean.W.WDPI.DPI
public import SFLean.W.WETA.GaussianEta
public import SFLean.W.WGAP.GaussianGap
public import SFLean.W.WOBS.ObservableMeasurability
public import SFLean.W.WSFK.Close
public import SFLean.W.WSFK01.PeriodicFormTransport
public import SFLean.W.WSFK02.Uniqueness
public import SFLean.W.WSFK03.Bound
public import SFLean.W.WSSA.SSA
public import SFLean.W.WTR.ProductTrace

@[expose] public section

namespace SFLean.Full.W.CLOSET

open SFLean.Full.Contrib

theorem ScalarFKStatement_of_open
    (hFK : SFLean.Full.Contrib.BHYP.FeynmanKacStatement)
    : SFLean.Full.Contrib.SUPT.ScalarFKStatement := by
  have v1 : SFLean.Full.Contrib.WSFK.PeriodicFormTransportStatement := SFLean.Full.W.WSFK01.PeriodicFormTransportStatement_holds
  have v2 : SFLean.Full.Contrib.WSFK.SpectralEnergyUniquenessStatement := SFLean.Full.W.WSFK02.SpectralEnergyUniquenessStatement_holds
  have v3 : SFLean.Full.Contrib.WSFK.PeriodicKernelBoundStatement := SFLean.Full.W.WSFK03.PeriodicKernelBoundStatement_holds
  exact SFLean.Full.W.WSFK.scalarFK_of_HFK_and_residuals hFK v1 v2 v3

theorem ProductTraceStatement_holds
    : SFLean.Full.Contrib.SUPT.ProductTraceStatement := by
  exact SFLean.Full.W.WTR.ProductTraceStatement_holds

theorem EntropySSAStatement_holds
    : SFLean.Full.Contrib.SUPT.EntropySSAStatement := by
  exact SFLean.Full.W.WSSA.EntropySSAStatement_holds

theorem MixtureDPIStatement_holds
    : SFLean.Full.Contrib.SUPT.MixtureDPIStatement := by
  exact SFLean.Full.W.WDPI.MixtureDPIStatement_holds

theorem SlabLawStatement_holds
    : SFLean.Full.Contrib.SUPT.SlabLawStatement := by
  exact SFLean.Full.W.ASLB.SlabLawStatement_holds

theorem FreeCutoffStatement_holds
    : SFLean.Full.Contrib.SUPT.FreeCutoffStatement := by
  have v0 : SFLean.Full.Contrib.AFC.IntervalDiameterLawStatement := SFLean.Full.W.AFC01.IntervalDiameterLawStatement_holds
  have v1 : SFLean.Full.Contrib.AFC.HalfMotionLawStatement := SFLean.Full.W.AFC02.HalfMotionLawStatement_holds
  have v2 : SFLean.Full.Contrib.AFC.MeshIndependenceLeafStatement := SFLean.Full.W.AFC03.MeshIndependenceLeafStatement_holds
  have v3 : SFLean.Full.Contrib.AFC.MeshMeanFromIntervalsStatement := SFLean.Full.W.AFC04.MeshMeanFromIntervalsStatement_holds
  have v4 : SFLean.Full.Contrib.AFC.MeshPowerFromIntervalsStatement := SFLean.Full.W.AFC05.MeshPowerFromIntervalsStatement_holds
  have v5 : SFLean.Full.Contrib.AFC.CenteredWordStatement := SFLean.Full.W.AFC06.CenteredWordStatement_holds
  have v6 : SFLean.Full.Contrib.AFC.RepeatedWordCountStatement := SFLean.Full.W.AFC07.RepeatedWordCountStatement_holds
  have v7 : SFLean.Full.Contrib.AFC.MarginMaximumStatement := SFLean.Full.W.AFC08.MarginMaximumStatement_holds
  have v8 : SFLean.Full.Contrib.AFC.MarginMeanStatement := SFLean.Full.W.AFC09.MarginMeanStatement_holds
  have v9 : SFLean.Full.Contrib.AFC.MarginWindowsStatement := SFLean.Full.W.AFC10.MarginWindowsStatement_holds
  have v10 : SFLean.Full.Contrib.AFC.DriftThresholdStatement := SFLean.Full.W.AFC11.DriftThresholdStatement_holds
  have v11 : SFLean.Full.Contrib.AFC.PinRegularStatement := SFLean.Full.W.AFC12.PinRegularStatement_holds
  have v12 : SFLean.Full.Contrib.AFC.TwoPinRegularStatement := SFLean.Full.W.AFC13.TwoPinRegularStatement_holds
  exact SFLean.Full.Contrib.AFC.freeCutoff_of_leaves v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12

theorem ObservableMeasurabilityStatement_holds
    : SFLean.Full.Contrib.SUPT.ObservableMeasurabilityStatement := by
  exact SFLean.Full.W.WOBS.ObservableMeasurabilityStatement_holds

theorem GaussianEtaStatement_holds
    : SFLean.Full.Contrib.SUPT.GaussianEtaStatement := by
  exact SFLean.Full.W.WETA.GaussianEtaStatement_holds

theorem GaussianGapStatement_holds
    : SFLean.Full.Contrib.SUPT.GaussianGapStatement := by
  exact SFLean.Full.W.WGAP.GaussianGapStatement_holds

end SFLean.Full.W.CLOSET
