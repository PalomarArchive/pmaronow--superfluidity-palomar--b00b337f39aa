module

public import SFLean.W.CC01.CFK.KilledGenerator
public import SFLean.W.CC01.CFK.EnergyLift
public import SFLean.W.CC01.CFK.NCRIClosure

@[expose] public section

set_option autoImplicit false

namespace SFLean.Full.W.CC01.CFK

open SFLean.Full.Contrib.CC01.CFK

theorem laplaceWeak_of_coreLift (hlift : ContainerCoreLaplaceLiftStatement) :
    ContainerLaplaceWeakStatement :=
  laplaceWeak_of_coreLift_and_weakGenerator hlift smoothWeakGenerator_holds

theorem containerHeatKernel_of_coreLift (hlift : ContainerCoreLaplaceLiftStatement) :
    Fix2.OP.ContainerHeatKernelStatementV2 :=
  containerHeatKernel_of_coreLeaves hlift smoothWeakGenerator_holds

theorem containerHeatKernel_of_killedEnergyDomain (henergy : ContainerKilledEnergyDomainStatement) :
    Fix2.OP.ContainerHeatKernelStatementV2 :=
  containerHeatKernel_of_coreLift (coreLaplaceLift_of_killedEnergyDomain henergy)

theorem ncriChallenge_of_coreLift
    (hModel : Contrib.CC01.NCRI.ModelFamilyStatement)
    (hlift : ContainerCoreLaplaceLiftStatement)
    (hRotation : Fix2.OP.ContainerRotatingDiagonalTraceStatementV2) :
    Challenge.V2.NCRI.NCRIChallengeStatement :=
  ncriChallenge_of_coreLeaves hModel hlift smoothWeakGenerator_holds hRotation

theorem ncriChallenge_of_killedEnergyDomain
    (hModel : Contrib.CC01.NCRI.ModelFamilyStatement)
    (henergy : ContainerKilledEnergyDomainStatement)
    (hRotation : Fix2.OP.ContainerRotatingDiagonalTraceStatementV2) :
    Challenge.V2.NCRI.NCRIChallengeStatement :=
  ncriChallenge_of_coreLift hModel (coreLaplaceLift_of_killedEnergyDomain henergy) hRotation

end SFLean.Full.W.CC01.CFK
