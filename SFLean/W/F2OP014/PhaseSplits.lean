module

public import SFLean.Full.Fix2.OP.PhaseSplits
public import SFLean.W.FOX013.Disintegration

@[expose] public section

/-! Phase integrability and torus loop disintegration for the fixed constructions. -/

namespace SFLean.Full.W.F2OP014

theorem TorusPhaseKernelIntegrabilityStatementV2_holds :
    SFLean.Full.Fix2.OP.TorusPhaseKernelIntegrabilityStatementV2 :=
  SFLean.Full.W.FOX013.TorusPhaseKernelIntegrabilityStatementV2_holds

theorem ContainerPhaseKernelIntegrabilityStatementV2_holds :
    SFLean.Full.Fix2.OP.ContainerPhaseKernelIntegrabilityStatementV2 :=
  SFLean.Full.W.FOX013.ContainerPhaseKernelIntegrabilityStatementV2_holds

theorem TorusTwistedLoopDisintegrationStatementV2_holds :
    SFLean.Full.Fix2.OP.TorusTwistedLoopDisintegrationStatementV2 :=
  SFLean.Full.W.FOX013.TorusTwistedLoopDisintegrationStatementV2_holds

end SFLean.Full.W.F2OP014
