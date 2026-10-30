module

public import SFLean.Full.Contrib.CC01.NCRI.Close
public import SFLean.W.CC01.CDT.SpectralTrace
public import SFLean.W.CC01.CDT.KernelIdentification

@[expose] public section

/-! NCRI closing diagnostic with the two untwisted container trace inputs replaced by the single
container Feynman–Kac eigenfunction leaf of `SFLean.W.CC01.CDT`. -/
namespace SFLean.Full.Contrib.CC01.NCRI

theorem ncri_challenge_cdt
    (hFactor : SFLean.Full.NCRI.Local.ReferenceFactorizationStatement)
    (hSource : SourceRowIdentityStatement)
    (hVulnerable : SFLean.Full.NCRI.Local.VulnerableTailStatement)
    (hFullCollision : SFLean.Full.NCRI.Local.CollisionReversalAssemblyStatement)
    (hModel : ModelFamilyStatement)
    (hAmplify : SlabAmplificationStatement)
    (hFK : SFLean.Full.Contrib.CC01.CDT.ContainerEigenfunctionKernelStatement)
    (hRotation : SFLean.Full.Fix2.OP.ContainerRotatingDiagonalTraceStatementV2)
    (hResponse : ScalarResponseFromTraceStatement) :
    SFLean.Full.Challenge.V2.NCRI.NCRIChallengeStatement :=
  ncri_challenge hFactor hSource hVulnerable hFullCollision hModel hAmplify
    (SFLean.Full.W.CC01.CDT.heatKernel_iff_eigenfunctions.2 hFK)
    (SFLean.Full.W.CC01.CDT.diagonalTrace_of_eigenfunctions hFK) hRotation hResponse

end SFLean.Full.Contrib.CC01.NCRI
