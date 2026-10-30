module

public import SFLean.W.RESID5.Adapters
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_RESID4_Native
public import SFLean.W.UFK.Port.W_RESID406_Close

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.RESID5


theorem P_W_RESID5_RESID4_ColoredFieldEnergyStatement_of_EuclideanWeightedKernelStatement_and_PeriodicWeightedKernelStatement
    (h0 : _root_.SFLean.Full.Contrib.RESID406.EuclideanWeightedKernelStatement)
    (h1 : _root_.SFLean.Full.Contrib.RESID406.PeriodicWeightedKernelStatement) :
    SFLean.Full.Contrib.UFK.P_Contrib_RESID4_ColoredFieldEnergyStatement :=
  SFLean.Full.W.UFK.P_W_RESID406_ColoredFieldEnergyStatement_of_residuals _root_.SFLean.Full.W.RESID404.PeriodicCoreChartStatement_holds _root_.SFLean.Full.W.RESID5.EuclideanWeightedFormStatement_holds h0 _root_.SFLean.Full.W.RESID5.PeriodicWeightedFormStatement_holds h1

end SFLean.Full.W.UFK
