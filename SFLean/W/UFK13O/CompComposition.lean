module

public import SFLean.W.UFK13O.CompScaleSplit
public import SFLean.W.UFK13O.CompActionCarrier

@[expose] public section

/-! The Euclidean field composition leaf. The free bridge disintegration (all positive
diagonal rates) and the carrier identification of the kernel action discharge the two
`UFK12S` residuals; the `UFK12S` reduction then gives the exact leaf. -/

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.W.UFK13O.Comp

theorem EuclideanFieldCompositionStatement_holds :
    SFLean.Full.Contrib.UFK.EuclideanFieldCompositionStatement :=
  SFLean.Full.W.UFK12S.EuclideanFieldCompositionStatement_of_residuals
    EuclideanBridgeDisintegrationStatement_holds
    EuclideanFieldActionCarrierStatement_holds

end SFLean.Full.W.UFK13O.Comp
