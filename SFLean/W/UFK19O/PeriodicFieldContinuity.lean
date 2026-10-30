module

public import SFLean.W.UFK19O.MixedIncrement

@[expose] public section

/-! Clamped strong continuity of every represented bounded-field periodic family. -/
noncomputable section
set_option autoImplicit false

namespace SFLean.Full.W.UFK19O

/-- The original leaf, with no added premises: the UFK19S reduction closed by the proved
mixed increment estimate. -/
theorem PeriodicFieldContinuityStatement_holds :
    SFLean.Full.Contrib.UFK.PeriodicFieldContinuityStatement :=
  UFK19S.PeriodicFieldContinuityStatement_of_residuals PeriodicMixedIncrementStatement_holds

end SFLean.Full.W.UFK19O
