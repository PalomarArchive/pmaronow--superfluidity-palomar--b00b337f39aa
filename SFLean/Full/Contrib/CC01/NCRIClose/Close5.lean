module

public import SFLean.Full.Contrib.CC01.NCRIClose.Close6
public import SFLean.W.CC01.Vuln.Proof

@[expose] public section

/-! NCRI combined closure with the vulnerable tail discharged: five residuals. -/
namespace SFLean.Full.Contrib.CC01.NCRIClose

theorem ncri_challenge_five
    (hFactor : SFLean.Full.NCRI.Local.ReferenceFactorizationStatement)
    (hSource : SFLean.Full.Contrib.CC01.NCRI.SourceRowIdentityStatement)
    (hModel : SFLean.Full.Contrib.CC01.NCRI.ModelFamilyStatement)
    (hFK : SFLean.Full.Contrib.CC01.CDT.ContainerEigenfunctionKernelStatement)
    (hRotation : SFLean.Full.Fix2.OP.ContainerRotatingDiagonalTraceStatementV2) :
    SFLean.Full.Challenge.V2.NCRI.NCRIChallengeStatement :=
  ncri_challenge_six hFactor hSource SFLean.Full.W.CC01.VulnerableTailStatement_holds hModel hFK
    hRotation

end SFLean.Full.Contrib.CC01.NCRIClose
