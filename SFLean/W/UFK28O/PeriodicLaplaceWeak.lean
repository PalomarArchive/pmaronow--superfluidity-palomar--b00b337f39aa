module

public import SFLean.W.UFK28O.FreeCoefficient
public import SFLean.W.UFK28O.ExitPair
public import SFLean.W.UFK28S.PeriodicLaplaceWeak

@[expose] public section

/-! The original UFK leaf: the lifted Laplace solution is identified by its variational
pairings. The two kernel estimates left open by UFK28S are proved in `FreeCoefficient`
and `ExitPair`; the variational reduction is UFK28/UFK28S's compiled argument. -/

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.W.UFK28O

theorem PeriodicLaplaceWeakStatement_holds :
    SFLean.Full.Contrib.UFK.PeriodicLaplaceWeakStatement :=
  SFLean.Full.W.UFK28S.PeriodicLaplaceWeakStatement_of_kernel_estimates
    PeriodicFreeCoefficientStatement_holds PeriodicExitPairBoundStatement_holds

end SFLean.Full.W.UFK28O
