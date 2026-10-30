module

public import SFLean.Full.Contrib.CC01.NCRIClose.Close5
public import SFLean.W.CC01.Source.Transfer

@[expose] public section

/-! NCRI combined closure with the source-row identity derived from the reference factorization:
four residuals. -/
namespace SFLean.Full.Contrib.CC01.NCRIClose

theorem ncri_challenge_four
    (hFactor : SFLean.Full.NCRI.Local.ReferenceFactorizationStatement)
    (hModel : SFLean.Full.Contrib.CC01.NCRI.ModelFamilyStatement)
    (hFK : SFLean.Full.Contrib.CC01.CDT.ContainerEigenfunctionKernelStatement)
    (hRotation : SFLean.Full.Fix2.OP.ContainerRotatingDiagonalTraceStatementV2) :
    SFLean.Full.Challenge.V2.NCRI.NCRIChallengeStatement :=
  ncri_challenge_five hFactor
    (SFLean.Full.W.CC01.Source.sourceRowIdentity_of_referenceFactorization hFactor) hModel hFK
    hRotation

end SFLean.Full.Contrib.CC01.NCRIClose
