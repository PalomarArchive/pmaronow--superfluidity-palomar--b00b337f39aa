module

public import SFLean.Full.Contrib.CC01.NCRI.AreaClosure
public import SFLean.Full.Contrib.CC01.NCRI.Response
public import SFLean.W.LNX003.Container
public import SFLean.W.LNX004.Covariance
public import SFLean.W.LNX055.Normalizer

@[expose] public section

namespace SFLean.Full.Contrib.CC01.NCRI

theorem ncri_challenge
    (hFactor : SFLean.Full.NCRI.Local.ReferenceFactorizationStatement)
    (hSource : SourceRowIdentityStatement)
    (hVulnerable : SFLean.Full.NCRI.Local.VulnerableTailStatement)
    (hFullCollision : SFLean.Full.NCRI.Local.CollisionReversalAssemblyStatement)
    (hModel : ModelFamilyStatement)
    (hAmplify : SlabAmplificationStatement)
    (hKernel : SFLean.Full.Fix2.OP.ContainerHeatKernelStatementV2)
    (hDiagonal : SFLean.Full.Fix2.OP.ContainerDiagonalTraceStatementV2)
    (hRotation : SFLean.Full.Fix2.OP.ContainerRotatingDiagonalTraceStatementV2)
    (hResponse : ScalarResponseFromTraceStatement) :
    SFLean.Full.Challenge.V2.NCRI.NCRIChallengeStatement :=
  ncri_challenge_of_area
    (area_family_from_leaves hFactor (source_row_disintegration hSource) hVulnerable
      hFullCollision hModel hAmplify)
    SFLean.Full.W.LNX055.NormalizerStatement_holds
    SFLean.Full.W.LNX003.ContainerAreaL2Statement_holds
    SFLean.Full.W.LNX056.RadiusStatement_holds
    (physical_classical_inertia hDiagonal)
    (rotating_regularity hKernel hDiagonal hRotation)
    SFLean.Full.W.LNX004.CovarianceRayleighStatement_holds
    (hResponse hKernel hDiagonal hRotation)

end SFLean.Full.Contrib.CC01.NCRI
