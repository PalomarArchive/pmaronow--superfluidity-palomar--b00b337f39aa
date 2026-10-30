module

public import SFLean.Full.Contrib.RESID4.Native
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_RESID303_Energy
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_RESID313_Native

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.UFK
open SFLean.Full.Contrib.RESID4


/-- Canonical obligation for RESID303.ProjectedEnergyTransportStatement. -/
def P_Contrib_RESID4_ProjectedContainerTransportStatement : Prop :=
  SFLean.Full.Contrib.UFK.P_Contrib_RESID303_ProjectedEnergyTransportStatement

/-- Canonical obligation for RESID313.WeightedSectorEnergyTransportStatement. -/
def P_Contrib_RESID4_ColoredFieldEnergyStatement : Prop :=
  SFLean.Full.Contrib.UFK.P_Contrib_RESID313_WeightedSectorEnergyTransportStatement

end SFLean.Full.Contrib.UFK
