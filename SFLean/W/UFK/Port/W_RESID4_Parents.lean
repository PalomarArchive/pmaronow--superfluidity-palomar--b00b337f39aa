module

public import SFLean.W.RESID4.Parents
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CMM08_Energy
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CMM24_NativeHeat
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_RESID4_Native
public import SFLean.W.UFK.Port.W_RESID311_Close
public import SFLean.W.UFK.Port.W_RESID313_Close

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.RESID4

open SFLean.Full.Contrib.RESID4

theorem P_W_RESID4_PeriodicSectorEnergyTransportStatement_of_periodicHubs
    (hc : _root_.SFLean.Full.Contrib.RESID4.PeriodicCoreChartStatement) (hm : _root_.SFLean.Full.Contrib.RESID4.PeriodicLiftMassStatement) :
    SFLean.Full.Contrib.UFK.P_Contrib_CMM08_PeriodicSectorEnergyTransportStatement :=
  SFLean.Full.W.UFK.P_W_RESID311_PeriodicSectorEnergyTransportStatement_of_residuals hc hm

theorem P_W_RESID4_CMM_NativeTiltedHeatActionStatement_of_ColoredFieldEnergyStatement
    (h : SFLean.Full.Contrib.UFK.P_Contrib_RESID4_ColoredFieldEnergyStatement) : SFLean.Full.Contrib.UFK.P_Contrib_CMM24_NativeTiltedHeatActionStatement :=
  SFLean.Full.W.UFK.P_W_RESID313_NativeTiltedHeatActionStatement_of_residuals h

end SFLean.Full.W.UFK
