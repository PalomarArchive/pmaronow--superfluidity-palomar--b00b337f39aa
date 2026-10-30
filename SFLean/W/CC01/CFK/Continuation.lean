module

public import SFLean.W.CC01.CFK.DenseLaplace
public import SFLean.W.CC01.CFK.Assembly

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.W.CC01.CFK

open SFLean.Full.Contrib.CC01.CFK

theorem laplaceResolvent_of_coreLeaves
    (hlift : ContainerCoreLaplaceLiftStatement) (hgen : ContainerSmoothWeakGeneratorStatement) :
    ContainerLaplaceResolventStatement :=
  laplaceResolvent_of_coreLift_and_weakGenerator hlift hgen

theorem containerHeatKernel_of_laplaceWeak (hw : ContainerLaplaceWeakStatement) :
    Fix2.OP.ContainerHeatKernelStatementV2 :=
  containerHeatKernel_of_variational_leaves zeroContinuity_holds hw

theorem containerHeatKernel_of_coreLeaves
    (hlift : ContainerCoreLaplaceLiftStatement) (hgen : ContainerSmoothWeakGeneratorStatement) :
    Fix2.OP.ContainerHeatKernelStatementV2 :=
  containerHeatKernel_of_laplaceWeak (laplaceWeak_of_coreLift_and_weakGenerator hlift hgen)

theorem containerEigenfunctions_of_coreLeaves
    (hlift : ContainerCoreLaplaceLiftStatement) (hgen : ContainerSmoothWeakGeneratorStatement) :
    Contrib.CC01.CDT.ContainerEigenfunctionKernelStatement :=
  CDT.eigenfunctions_of_heatKernel (containerHeatKernel_of_coreLeaves hlift hgen)

theorem containerTraceIdentity_of_coreLeaves
    (hlift : ContainerCoreLaplaceLiftStatement) (hgen : ContainerSmoothWeakGeneratorStatement) :
    Fix2.OP.ContainerBoseTraceIdentityStatementV2 :=
  CDT.traceIdentity_of_heatKernel (containerHeatKernel_of_coreLeaves hlift hgen)

end SFLean.Full.W.CC01.CFK
