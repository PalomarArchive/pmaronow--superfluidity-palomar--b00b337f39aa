module

public import SFLean.W.CC01.CFK.Continuation
public import SFLean.Full.Contrib.CC01.NCRIClose.CloseCFK

@[expose] public section

set_option autoImplicit false

namespace SFLean.Full.W.CC01.CFK

open SFLean.Full.Contrib.CC01.CFK

theorem ncriChallenge_of_laplaceWeak
    (hModel : Contrib.CC01.NCRI.ModelFamilyStatement)
    (hLaplace : ContainerLaplaceWeakStatement)
    (hRotation : Fix2.OP.ContainerRotatingDiagonalTraceStatementV2) :
    Challenge.V2.NCRI.NCRIChallengeStatement :=
  Contrib.CC01.NCRIClose.ncri_challenge_cfk hModel zeroContinuity_holds hLaplace hRotation

theorem ncriChallenge_of_coreLeaves
    (hModel : Contrib.CC01.NCRI.ModelFamilyStatement)
    (hlift : ContainerCoreLaplaceLiftStatement)
    (hgen : ContainerSmoothWeakGeneratorStatement)
    (hRotation : Fix2.OP.ContainerRotatingDiagonalTraceStatementV2) :
    Challenge.V2.NCRI.NCRIChallengeStatement :=
  ncriChallenge_of_laplaceWeak hModel (laplaceWeak_of_coreLift_and_weakGenerator hlift hgen) hRotation

end SFLean.Full.W.CC01.CFK
