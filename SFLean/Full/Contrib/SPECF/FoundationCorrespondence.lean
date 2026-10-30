module

public import SFLean.Full.Challenge.V3.NCRIFKDefinitions
public import SFLean.W.BHYP.Container

@[expose] public section

namespace SFLean.Full.Contrib.SPECF

theorem unitLength_eq :
    Challenge.V3.Foundation.unitLength = Fix2.OP.unitLength := rfl

theorem configurationStart_eq :
    @Challenge.V3.Foundation.configurationStart = @Fix2.OP.configurationStart := rfl

theorem containerKernelMass_eq :
    Challenge.V3.Foundation.containerKernelMass = Fix2.OP.containerKernelMass := rfl

theorem containerKernel_eq :
    Challenge.V3.Foundation.containerKernel = Fix2.OP.containerKernel := rfl

theorem kernelPair_eq :
    @Challenge.V3.Foundation.kernelPair = @BHYP.kernelPair := rfl

theorem KernelEnergyStatement_eq :
    @Challenge.V3.Foundation.KernelEnergyStatement = @BHYP.KernelEnergyStatement := rfl

theorem ContainerFeynmanKacStatement_eq :
    Challenge.V3.Foundation.ContainerFeynmanKacStatement =
      BHYP.ContainerFeynmanKacStatement := rfl

theorem heatOperator_eq :
    @Challenge.V3.Foundation.heatOperator = @Operators.heatOperator := rfl

theorem S01Statement_eq :
    Challenge.V3.Foundation.S01Statement = Fix2.OP.ContainerHeatKernelStatementV2 := rfl

theorem container_of_HFK (h : BHYP.FeynmanKacStatement) :
    Challenge.V3.Foundation.ContainerFeynmanKacStatement := h.2.2

theorem S01_of_container (h : Challenge.V3.Foundation.ContainerFeynmanKacStatement) :
    Challenge.V3.Foundation.S01Statement :=
  W.CC01.CFK.containerHeatKernel_of_killedEnergyDomain
    (W.BHYP.ContainerKilledEnergyDomainStatement_of_container h)

theorem S01_of_HFK (h : BHYP.FeynmanKacStatement) :
    Challenge.V3.Foundation.S01Statement := W.BHYP.ContainerHeatKernelStatementV2_holds h

end SFLean.Full.Contrib.SPECF
