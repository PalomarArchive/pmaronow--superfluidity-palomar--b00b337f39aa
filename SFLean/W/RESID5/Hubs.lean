module

public import SFLean.Full.Contrib.RESID5.Hubs
public import SFLean.W.RESID4.Energy
public import SFLean.W.RESID4.KernelSeries

@[expose] public section

namespace SFLean.Full.W.RESID5

 theorem ScalarEnergyTransportStatement_holds :
    SFLean.Full.Contrib.RESID5.ScalarEnergyTransportStatement :=
  SFLean.Full.W.RESID4.ScalarEnergyTransportStatement_holds

 theorem WeakHeatActionStatement_holds :
    SFLean.Full.Contrib.RESID5.WeakHeatActionStatement :=
  SFLean.Full.W.RESID4.WeakEnergyActionStatement_holds

 theorem NuclearKernelStatement_holds :
    SFLean.Full.Contrib.RESID5.NuclearKernelStatement :=
  SFLean.Full.W.RESID4.NuclearKernelStatement_holds

 theorem InvariantFormCompressionStatement_holds :
    SFLean.Full.Contrib.RESID5.InvariantFormCompressionStatement := by
  intro H K ι κ _ _ _ _ _ _ _ _ D E q v P M e hP hi hd hv
  exact SFLean.Full.W.RESID401.formEnergyFamily_restrict D E q v P M e hP hi hd hv

end SFLean.Full.W.RESID5
