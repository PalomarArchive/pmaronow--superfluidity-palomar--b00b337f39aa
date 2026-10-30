module

public import SFLean.W.RESID412S.Periodic
public import SFLean.W.RESID5.BridgeComposition

@[expose] public section

namespace SFLean.Full.W.RESID412S

theorem LocalBridgeConvolutionStatement_holds :
    SFLean.Full.Contrib.RESID4.LocalBridgeConvolutionStatement :=
  SFLean.Full.W.RESID412.LocalBridgeConvolutionStatement_of_composition
    EuclideanBridgeCompositionStatement_holds PeriodicBridgeCompositionStatement_holds

theorem NativeBridgeHalfConvolutionStatement_holds :
    SFLean.Full.Contrib.RESID321.NativeBridgeHalfConvolutionStatement :=
  LocalBridgeConvolutionStatement_holds

theorem NativeBridgeRowSquareStatement_holds :
    SFLean.Full.Contrib.RESID321.NativeBridgeRowSquareStatement :=
  SFLean.Full.W.RESID321.NativeBridgeRowSquareStatement_of_convolution
    LocalBridgeConvolutionStatement_holds

theorem KilledBridgeCompositionStatement_holds :
    SFLean.Full.Contrib.RESID5.KilledBridgeCompositionStatement :=
  SFLean.Full.W.RESID5.KilledBridgeCompositionStatement_of_branches
    EuclideanBridgeCompositionStatement_holds PeriodicBridgeCompositionStatement_holds

end SFLean.Full.W.RESID412S
