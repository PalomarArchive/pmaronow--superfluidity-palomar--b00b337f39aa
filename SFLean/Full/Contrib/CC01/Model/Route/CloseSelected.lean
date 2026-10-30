module

public import SFLean.Full.Contrib.CC01.Model.Route.SelectedArea

@[expose] public section

namespace SFLean.Full.Contrib.CC01.Model.Route

/-- The corrected internal selection removes the moment leaf from the current NCRI closure. -/
theorem ncri_challenge_selected
    (hRefresh : Move.RefreshMeasurableStatement)
    (hPhysical : Move.PhysicalSupportStatement)
    (hRows : Concrete.RowBoundsStatement)
    (hLift : SFLean.Full.Contrib.CC01.CFK.ContainerCoreLaplaceLiftStatement)
    (hGen : SFLean.Full.Contrib.CC01.CFK.ContainerSmoothWeakGeneratorStatement)
    (hEndpoint : SFLean.Full.Contrib.CC01.Rot.EndpointGradientLimitStatement) :
    SFLean.Full.Challenge.V2.NCRI.NCRIChallengeStatement := by
  have hMove := Move.move_projection_of_refresh_measurable route_coding hRefresh
  have hSupport := Move.move_support_of_physical_support hRefresh hPhysical
  have hRouteArea := Move.route_area_of_refresh_measurable hRefresh
  have hArea := area_family_selected hMove hSupport hRouteArea hRows
  have hKernel := SFLean.Full.W.CC01.CFK.containerHeatKernel_of_variational_leaves
    SFLean.Full.W.CC01.CFK.zeroContinuity_holds
    (SFLean.Full.W.CC01.CFK.laplaceWeak_of_coreLift_and_weakGenerator hLift hGen)
  have hFK := SFLean.Full.W.CC01.CDT.heatKernel_iff_eigenfunctions.1 hKernel
  have hDiagonal := SFLean.Full.W.CC01.CDT.diagonalTrace_of_eigenfunctions hFK
  have hRotation := SFLean.Full.Contrib.CC01.Rot.rotating_trace_of_leaves
    (SFLean.Full.Contrib.CC01.Rot.gaussianTaylorLimit_of_endpointGradient hEndpoint)
    SFLean.Full.W.CC01.Rot.symmetricWeakEigen_holds
  exact SFLean.Full.Contrib.CC01.NCRI.ncri_challenge_of_area hArea
    SFLean.Full.W.LNX055.NormalizerStatement_holds SFLean.Full.W.LNX003.ContainerAreaL2Statement_holds
    SFLean.Full.W.LNX056.RadiusStatement_holds
    (SFLean.Full.Contrib.CC01.NCRI.physical_classical_inertia hDiagonal)
    (SFLean.Full.Contrib.CC01.NCRI.rotating_regularity hKernel hDiagonal hRotation)
    SFLean.Full.W.LNX004.CovarianceRayleighStatement_holds
    (SFLean.Full.W.CC01.ScalarResponseFromTraceStatement_holds hKernel hDiagonal hRotation)

end SFLean.Full.Contrib.CC01.Model.Route
