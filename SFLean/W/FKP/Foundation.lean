module

public import SFLean.W.FKP.EnergyDomain
public import SFLean.W.FKP.InnerGeometry

@[expose] public section

set_option autoImplicit false

namespace SFLean.Full.W.FKP

open SFLean.Full.Contrib.FKP SFLean.Full.Contrib.CC01.CFK

/-- Three analytic leaves suffice; the geometric exhaustion has been proved. -/
theorem containerHeatKernel_of_free_and_convergence
    (hfree : FreeGaussianGraphLiftStatement) (hcmp : ContainerFreeIncrementComparisonStatement)
    (hconv : ContainerInnerLaplaceConvergenceStatement) :
    SFLean.Full.Fix2.OP.ContainerHeatKernelStatementV2 :=
  containerHeatKernel_of_free_and_inner hfree hcmp ContainerInnerExhaustionStatement_holds hconv

/-- The same leaves imply exactly the original CC01 inclusion. -/
theorem killedEnergyDomain_of_free_and_convergence
    (hfree : FreeGaussianGraphLiftStatement) (hcmp : ContainerFreeIncrementComparisonStatement)
    (hconv : ContainerInnerLaplaceConvergenceStatement) : ContainerKilledEnergyDomainStatement :=
  killedEnergyDomain_of_free_and_inner hfree hcmp ContainerInnerExhaustionStatement_holds hconv

end SFLean.Full.W.FKP
