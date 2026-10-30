module

public import SFLean.W.RESID14.Dilation
public import SFLean.W.RESID14.Register
public import SFLean.W.RESID14.Product

@[expose] public section

namespace SFLean.Full.W.RESID14

theorem ColorDilationStatement_holds : SFLean.Full.Contrib.AFD29.ColorDilationStatement :=
  ColorDilationStatement_of_residuals ProductCoordinatesStatement_holds FiniteRegisterStatement_holds

end SFLean.Full.W.RESID14
