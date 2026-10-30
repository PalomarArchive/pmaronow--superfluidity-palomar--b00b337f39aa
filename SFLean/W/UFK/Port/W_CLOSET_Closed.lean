module

public import SFLean.W.CLOSET.Closed
public import SFLean.W.UFK.Base
public import SFLean.W.UFK.Port.W_WSFK_Close

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.CLOSET


open SFLean.Full.Contrib

theorem P_W_CLOSET_ScalarFKStatement_of_open
    (hFK : SFLean.Full.Contrib.UFK.BasisStatement)
    : _root_.SFLean.Full.Contrib.SUPT.ScalarFKStatement := by
  have v1 : _root_.SFLean.Full.Contrib.WSFK.PeriodicFormTransportStatement := _root_.SFLean.Full.W.WSFK01.PeriodicFormTransportStatement_holds
  have v2 : _root_.SFLean.Full.Contrib.WSFK.SpectralEnergyUniquenessStatement := _root_.SFLean.Full.W.WSFK02.SpectralEnergyUniquenessStatement_holds
  have v3 : _root_.SFLean.Full.Contrib.WSFK.PeriodicKernelBoundStatement := _root_.SFLean.Full.W.WSFK03.PeriodicKernelBoundStatement_holds
  exact SFLean.Full.W.UFK.P_W_WSFK_scalarFK_of_HFK_and_residuals hFK v1 v2 v3

end SFLean.Full.W.UFK
