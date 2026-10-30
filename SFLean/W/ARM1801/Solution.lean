module

public import SFLean.W.ARM1801.KineticFiber
public import SFLean.W.ARM1801.GradientRule

@[expose] public section

namespace SFLean.Full.W.ARM1801

theorem KineticFiberIdentityStatement_holds :
    SFLean.Full.Contrib.ARM18.KineticFiberIdentityStatement :=
  KineticFiberIdentityStatement_of_residuals InsertionGradientRuleStatement_holds
    NormalizedMultiplierLipschitzStatement_holds

end SFLean.Full.W.ARM1801
