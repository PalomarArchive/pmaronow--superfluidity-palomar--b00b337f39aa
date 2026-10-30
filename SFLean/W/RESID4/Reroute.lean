module

public import SFLean.W.RESID3.Reroute
public import SFLean.W.RESID208.Kernel
public import SFLean.W.RESID317.Smoothing

@[expose] public section

namespace SFLean.Full.W.RESID4

/-- The corrected sections theorem applies because certified Gibbs smoothing
supplies its explicit convergence guard. -/
theorem TiltStatesStatement_holds : SFLean.Full.Contrib.ACAL.TiltStatesStatement :=
  SFLean.Full.W.RESID3.TiltStatesStatement_of_GibbsRootJetSummabilityStatement
    SFLean.Full.W.RESID208.CovarianceKernelStatement_holds
    SFLean.Full.W.RESID317.GibbsRootJetSummabilityStatement_holds

end SFLean.Full.W.RESID4
