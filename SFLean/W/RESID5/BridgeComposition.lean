module

public import SFLean.Full.Contrib.RESID5.BridgeComposition
public import SFLean.W.RESID412.Close
public import SFLean.W.RESID321.RowSquare

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace SFLean.Full.W.RESID5
open SFLean.Full.Contrib SFLean.Full.Thermal.Energy

 theorem EuclideanBridgeCompositionStatement_of_KilledBridgeCompositionStatement
    (h : RESID5.KilledBridgeCompositionStatement) :
    RESID412.EuclideanBridgeCompositionStatement := by
  intro R hR s t x z
  simpa only [RESID321.killedKernelMass, pointLaw, univ_inter] using
    h (.container univ) isOpen_univ R hR trivial s t x z

 theorem PeriodicBridgeCompositionStatement_of_KilledBridgeCompositionStatement
    (h : RESID5.KilledBridgeCompositionStatement) :
    RESID412.PeriodicBridgeCompositionStatement := by
  intro L R hR hp s t x z
  exact h (.torus L) trivial R hR hp s t x z

 theorem KilledBridgeCompositionStatement_of_branches
    (hE : RESID412.EuclideanBridgeCompositionStatement)
    (hT : RESID412.PeriodicBridgeCompositionStatement) :
    RESID5.KilledBridgeCompositionStatement := by
  intro g hg R hR hp s t x z
  cases g with
  | container U => exact hE (U ∩ R) (hg.inter hR) s t x z
  | torus L => exact hT L R hR hp s t x z

 theorem LocalBridgeConvolutionStatement_of_KilledBridgeCompositionStatement
    (h : RESID5.KilledBridgeCompositionStatement) :
    RESID4.LocalBridgeConvolutionStatement :=
  SFLean.Full.W.RESID412.LocalBridgeConvolutionStatement_of_composition
    (EuclideanBridgeCompositionStatement_of_KilledBridgeCompositionStatement h)
    (PeriodicBridgeCompositionStatement_of_KilledBridgeCompositionStatement h)

 theorem NativeBridgeHalfConvolutionStatement_of_KilledBridgeCompositionStatement
    (h : RESID5.KilledBridgeCompositionStatement) :
    RESID321.NativeBridgeHalfConvolutionStatement :=
  LocalBridgeConvolutionStatement_of_KilledBridgeCompositionStatement h

 theorem NativeBridgeRowSquareStatement_of_KilledBridgeCompositionStatement
    (h : RESID5.KilledBridgeCompositionStatement) :
    RESID321.NativeBridgeRowSquareStatement :=
  SFLean.Full.W.RESID321.NativeBridgeRowSquareStatement_of_convolution
    (LocalBridgeConvolutionStatement_of_KilledBridgeCompositionStatement h)

end SFLean.Full.W.RESID5
