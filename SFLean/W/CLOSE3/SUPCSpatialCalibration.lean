module

public import SFLean.W.CLOSE3.Imports

@[expose] public section

namespace SFLean.Full.W.CLOSE3

theorem ContainerSpatialCalibrationStatement_of_open
    (hselector : SFLean.Full.Contrib.FRONT07S.FastSeriesDisagreementStatement)
    (hbridge : SFLean.Full.Contrib.FRONT08S.SmoothCoreBridgeActionStatement) :
    SFLean.Full.Contrib.SUPC.SpatialCalibrationStatement :=
  CLOSE2.ContainerSpatialCalibrationStatement_of_open
    FRONT01.LabelledHalfRowsStatement_holds
    FRONT02.ProjectedHalfRowActionStatement_holds
    FRONT03.SymmetricSpectralRestrictionStatement_holds
    FRONT04S.HalfKernelRowsStatement_holds
    FRONT05.OldLabelSpectrumStatement_holds
    FRONT06.ProjectedRowActionStatement_holds
    RESID407S.LocalTensorCoreTestingStatement_holds
    RESID407S.LocalTensorTotalStatement_holds
    RESID407S.ZeroLocalTensorCoreStatement_holds
    (FRONT07S.SelectedEvaluationStatement_of_fastSeries hselector)
    (FRONT08S.LocalBridgeEnergyRepresentationStatement_of_smooth_core hbridge)
    FRONT09.KilledBridgeCompositionStatement_holds

end SFLean.Full.W.CLOSE3
