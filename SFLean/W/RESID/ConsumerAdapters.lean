module

public import SFLean.W.RESID.CovarianceKinetic
public import SFLean.W.RESID.HeatCompression
public import SFLean.W.ACAL44.Companion

@[expose] public section

namespace SFLean.Full.W.RESID

theorem CompanionSimpleStatesStatement_of_columns_and_kernel
    (hc : SFLean.Full.Contrib.ACAL44.HalfKernelColumnsStatement)
    (hk : SFLean.Full.Contrib.ACAL44.CovarianceKernelStatement) :
    SFLean.Full.Contrib.ACAL.CompanionSimpleStatesStatement :=
  ACAL44.CompanionSimpleStatesStatement_of_residuals hc CovarianceKineticStatement_holds hk

theorem KineticEntropyStatement_of_heat_and_compression
    (hh : SFLean.Full.Contrib.AFD12.LocalHeatStatement)
    (hc : SFLean.Full.Contrib.ACAL19.BosonicHeatCompressionStatement) :
    SFLean.Full.Contrib.AFD.KineticEntropyStatement :=
  AFD12.KineticEntropyStatement_of_positive_residuals hh
    (PositiveBoseFamilyTraceStatement_of_BosonicHeatCompressionStatement hc)

end SFLean.Full.W.RESID
