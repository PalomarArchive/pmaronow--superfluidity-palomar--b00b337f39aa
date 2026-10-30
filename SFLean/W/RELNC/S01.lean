module

public import SFLean.W.FKP.Foundation
public import SFLean.W.FKW1.GraphLift
public import SFLean.W.FKW2.Comparison
public import SFLean.W.FKW3.InnerLaplace
public import SFLean.Full.Contrib.CC01.NCRISolution

@[expose] public section

set_option autoImplicit false

namespace SFLean.Full.W.RELNC

theorem ContainerHeatKernelStatementV2_holds :
    SFLean.Full.Fix2.OP.ContainerHeatKernelStatementV2 :=
  SFLean.Full.W.FKP.containerHeatKernel_of_free_and_convergence
    SFLean.Full.W.FKW1.FreeGaussianGraphLiftStatement_holds
    SFLean.Full.W.FKW2.ContainerFreeIncrementComparisonStatement_holds
    SFLean.Full.W.FKW3.ContainerInnerLaplaceConvergenceStatement_holds

theorem ncri_challenge : SFLean.Full.Challenge.V2.NCRI.NCRIChallengeStatement :=
  SFLean.Full.Contrib.CC01.NCRISolution.theorem_1_2_of_S01
    ContainerHeatKernelStatementV2_holds

end SFLean.Full.W.RELNC
