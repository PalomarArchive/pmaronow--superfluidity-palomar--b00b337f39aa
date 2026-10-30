module

public import SFLean.Full.Contrib.SUPT.Foundations
public import SFLean.W.SDX025.KernelProductTrace

@[expose] public section

set_option autoImplicit false

namespace SFLean.Full.W.WTR

/-- Specialize the represented L² kernel product trace to restricted torus laws. -/
theorem ProductTraceStatement_holds : SFLean.Full.Contrib.SUPT.ProductTraceStatement := by
  intro N L G _
  exact SFLean.Full.W.SDX025.KernelProductTraceStatement_holds
    ((SFLean.Full.Challenge.V2.Stiffness.Paths.torusLebesgue N L).restrict G)

end SFLean.Full.W.WTR
