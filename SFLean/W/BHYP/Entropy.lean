module

public import SFLean.W.BHYP.SSA
public import SFLean.W.BHYP.DPI
public import SFLean.W.ENW026.UnitMiddle

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.W.BHYP

theorem CommonMixtureStatement_holds
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (a : HilbertBasis ℕ ℂ E) : Entropy.CommonMixtureStatement a :=
  CommonMixtureDataProcessingStatement_holds E a

theorem SubadditivityStatement_holds (A C : Type) [Countable A] [Countable C] :
    Entropy.SubadditivityStatement A C :=
  Entropy.subadditivity (StrongSubadditivityStatement_holds A Unit C)
    ENW026.UnitMiddleTransportStatement_holds

end SFLean.Full.W.BHYP
