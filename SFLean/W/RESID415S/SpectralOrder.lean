module

public import SFLean.W.RESID415S.Close
public import SFLean.W.RESID415S.Maximum
public import SFLean.W.RESID415S.Modulus

@[expose] public section

noncomputable section

namespace SFLean.Full.W.RESID415S
open SFLean.Full.Contrib.RESID415S

/-- The native weak maximum principle follows from the proved modulus contraction. -/
theorem NativeWeakMaximumStatement_holds : NativeWeakMaximumStatement :=
  NativeWeakMaximumStatement_of_modulus NativeModulusStatement_holds

/-- Reality and nonnegativity of the literal positive-time spectral kernel,
at precisely the original leaf type. -/
theorem SpectralKernelOrderStatement_holds :
    SFLean.Full.Contrib.RESID4.SpectralKernelOrderStatement :=
  SpectralKernelOrderStatement_of_maximum NativeWeakMaximumStatement_holds

end SFLean.Full.W.RESID415S
