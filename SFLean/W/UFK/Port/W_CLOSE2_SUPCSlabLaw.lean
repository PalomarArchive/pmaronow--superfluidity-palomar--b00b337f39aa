module

public import SFLean.W.CLOSE2.SUPCSlabLaw
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_SUPC_Residuals
public import SFLean.W.UFK.Port.W_CSLB_Close

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.CLOSE2


theorem P_W_CLOSE2_ContainerSlabLawStatement_holds
    : SFLean.Full.Contrib.UFK.P_Contrib_SUPC_SlabLawStatement := by
  have r0 : SFLean.Full.Contrib.UFK.P_Contrib_SUPC_SlabLawStatement := SFLean.Full.W.UFK.P_W_CSLB_SlabLawStatement_holds
  exact r0

end SFLean.Full.W.UFK
