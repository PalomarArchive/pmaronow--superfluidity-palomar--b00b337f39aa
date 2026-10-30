module

public import SFLean.Full.Contrib.CC01.NCRIClose.CloseLeaves
public import SFLean.W.CC01.CFK.Continuation
public import SFLean.W.CC01.CFK.ZeroContinuity

@[expose] public section

/-! NCRI combined closure at the finest current leaves: model family, the two container
Laplace/generator core leaves, and the two rotating-trace leaves. Zero-time continuity is proved. -/
namespace SFLean.Full.Contrib.CC01.NCRIClose

theorem ncri_challenge_core
    (hModel : SFLean.Full.Contrib.CC01.NCRI.ModelFamilyStatement)
    (hLift : SFLean.Full.Contrib.CC01.CFK.ContainerCoreLaplaceLiftStatement)
    (hGen : SFLean.Full.Contrib.CC01.CFK.ContainerSmoothWeakGeneratorStatement)
    (hGauss : SFLean.Full.Contrib.CC01.Rot.GaussianTaylorLimitStatement)
    (hWeak : SFLean.Full.Contrib.CC01.Rot.SymmetricWeakEigenStatement) :
    SFLean.Full.Challenge.V2.NCRI.NCRIChallengeStatement :=
  ncri_challenge_leaves hModel SFLean.Full.W.CC01.CFK.zeroContinuity_holds
    (SFLean.Full.W.CC01.CFK.laplaceWeak_of_coreLift_and_weakGenerator hLift hGen) hGauss hWeak

end SFLean.Full.Contrib.CC01.NCRIClose
