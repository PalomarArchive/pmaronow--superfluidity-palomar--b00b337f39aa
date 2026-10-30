module

public import SFLean.W.CFD09.Convolution
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CFD_Dict

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.CFD09


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

open SFLean.Full.Defs.Paths
open SFLean.Full.Contrib.CFD

attribute [local irreducible] containerField symmetricContainerField

theorem P_W_CFD09_FieldConvolutionStatement_holds :
    SFLean.Full.Contrib.UFK.P_Contrib_CFD_FieldConvolutionStatement := by
  intro _hFK q hq J _hJ _hJN W hW R hR
  filter_upwards [hR] with X hX
  rw [_root_.SFLean.Full.W.CFD09.loopWeight_half_square q hq J W hW X]
  exact _root_.SFLean.Full.W.AFD09.represented_row_square _ _ (R X) hX

end SFLean.Full.W.UFK
