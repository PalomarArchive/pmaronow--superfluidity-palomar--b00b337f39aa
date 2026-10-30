module

public import SFLean.W.RESID406S.Euclidean
public import SFLean.W.RESID406S.Periodic
public import SFLean.W.RESID406.Close
public import SFLean.W.RESID404.Close
public import SFLean.W.RESID5.PotentialTransport

@[expose] public section

set_option autoImplicit false

namespace SFLean.Full.W.RESID406S

theorem ColoredFieldEnergyStatement_holds :
    SFLean.Full.Contrib.RESID4.ColoredFieldEnergyStatement :=
  RESID406.ColoredFieldEnergyStatement_of_residuals
    RESID404.PeriodicCoreChartStatement_holds
    RESID5.EuclideanWeightedFormStatement_holds EuclideanWeightedKernelStatement_holds
    RESID5.PeriodicWeightedFormStatement_holds PeriodicWeightedKernelStatement_holds

end SFLean.Full.W.RESID406S
