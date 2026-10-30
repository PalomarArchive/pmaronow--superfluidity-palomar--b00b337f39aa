module

public import SFLean.Full.Contrib.CC01.NCRI.CloseCDT
public import SFLean.W.CC01.Coll.Assembly
public import SFLean.W.CC01.Amp.Solution

@[expose] public section

/-! NCRI Challenge (Theorem 1.2, conditional on its thermal supply): combined closure with the proved
collision-reversal and slab-amplification leaves discharged. -/
namespace SFLean.Full.Contrib.CC01.NCRIClose

theorem ncri_challenge
    (hFactor : SFLean.Full.NCRI.Local.ReferenceFactorizationStatement)
    (hSource : SFLean.Full.Contrib.CC01.NCRI.SourceRowIdentityStatement)
    (hVulnerable : SFLean.Full.NCRI.Local.VulnerableTailStatement)
    (hModel : SFLean.Full.Contrib.CC01.NCRI.ModelFamilyStatement)
    (hFK : SFLean.Full.Contrib.CC01.CDT.ContainerEigenfunctionKernelStatement)
    (hRotation : SFLean.Full.Fix2.OP.ContainerRotatingDiagonalTraceStatementV2)
    (hResponse : SFLean.Full.Contrib.CC01.NCRI.ScalarResponseFromTraceStatement) :
    SFLean.Full.Challenge.V2.NCRI.NCRIChallengeStatement :=
  SFLean.Full.Contrib.CC01.NCRI.ncri_challenge_cdt hFactor hSource hVulnerable
    SFLean.Full.W.CC01.CollisionReversalAssemblyStatement_holds hModel
    SFLean.Full.W.CC01.SlabAmplificationStatement_holds hFK hRotation hResponse

end SFLean.Full.Contrib.CC01.NCRIClose
