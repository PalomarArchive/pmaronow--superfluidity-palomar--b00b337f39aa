module

public import SFLean.Full.Fix2.OP.PathSplits
public import SFLean.W.FOX010.KernelFinite
public import SFLean.W.FOX006.TorusMass
public import SFLean.W.FOX006.ContainerMass

@[expose] public section

namespace SFLean.Full.W.F2OP010

theorem torusKernelFinite : SFLean.Full.Fix2.OP.TorusKernelFiniteStatementV2 := by
  exact SFLean.Full.W.FOX010.TorusKernelFiniteStatementV2_holds

theorem containerKernelFinite : SFLean.Full.Fix2.OP.ContainerKernelFiniteStatementV2 := by
  exact SFLean.Full.W.FOX010.ContainerKernelFiniteStatementV2_holds

theorem torusLoopDisintegration :
    SFLean.Full.Fix2.OP.TorusLoopDisintegrationStatementV2 := by
  exact SFLean.Full.W.FOX006.TorusLoopDisintegrationStatementV2_holds

theorem containerLoopDisintegration :
    SFLean.Full.Fix2.OP.ContainerLoopDisintegrationStatementV2 := by
  exact SFLean.Full.W.FOX006.ContainerLoopDisintegrationStatementV2_holds

end SFLean.Full.W.F2OP010
