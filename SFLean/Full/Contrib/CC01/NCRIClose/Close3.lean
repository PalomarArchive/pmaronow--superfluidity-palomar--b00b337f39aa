module

public import SFLean.Full.Contrib.CC01.NCRIClose.Close4
public import SFLean.W.CC01.Factor.Solution

@[expose] public section

/-! NCRI combined closure with the container reference factorization discharged: three residuals. -/
namespace SFLean.Full.Contrib.CC01.NCRIClose

theorem ncri_challenge_three
    (hModel : SFLean.Full.Contrib.CC01.NCRI.ModelFamilyStatement)
    (hFK : SFLean.Full.Contrib.CC01.CDT.ContainerEigenfunctionKernelStatement)
    (hRotation : SFLean.Full.Fix2.OP.ContainerRotatingDiagonalTraceStatementV2) :
    SFLean.Full.Challenge.V2.NCRI.NCRIChallengeStatement :=
  ncri_challenge_four SFLean.Full.W.CC01.ReferenceFactorizationStatement_holds hModel hFK hRotation

end SFLean.Full.Contrib.CC01.NCRIClose
