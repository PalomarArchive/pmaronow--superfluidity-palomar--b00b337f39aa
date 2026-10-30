module

public import SFLean.Full.Contrib.CC01.NCRIClose.Close
public import SFLean.W.CC01.SResp.Scalar

@[expose] public section

/-! NCRI combined closure with the scalar response adapter discharged: six residuals. -/
namespace SFLean.Full.Contrib.CC01.NCRIClose

theorem ncri_challenge_six
    (hFactor : SFLean.Full.NCRI.Local.ReferenceFactorizationStatement)
    (hSource : SFLean.Full.Contrib.CC01.NCRI.SourceRowIdentityStatement)
    (hVulnerable : SFLean.Full.NCRI.Local.VulnerableTailStatement)
    (hModel : SFLean.Full.Contrib.CC01.NCRI.ModelFamilyStatement)
    (hFK : SFLean.Full.Contrib.CC01.CDT.ContainerEigenfunctionKernelStatement)
    (hRotation : SFLean.Full.Fix2.OP.ContainerRotatingDiagonalTraceStatementV2) :
    SFLean.Full.Challenge.V2.NCRI.NCRIChallengeStatement :=
  ncri_challenge hFactor hSource hVulnerable hModel hFK hRotation
    SFLean.Full.W.CC01.ScalarResponseFromTraceStatement_holds

end SFLean.Full.Contrib.CC01.NCRIClose
