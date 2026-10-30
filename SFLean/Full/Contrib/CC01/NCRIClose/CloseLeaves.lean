module

public import SFLean.Full.Contrib.CC01.NCRIClose.CloseCFK
public import SFLean.Full.Contrib.CC01.Rot.Solution

@[expose] public section

/-! NCRI combined closure at the finest current leaves: the model family, the two container
Feynman–Kac semigroup leaves and the two rotating-trace leaves. -/
namespace SFLean.Full.Contrib.CC01.NCRIClose

theorem ncri_challenge_leaves
    (hModel : SFLean.Full.Contrib.CC01.NCRI.ModelFamilyStatement)
    (hZero : SFLean.Full.Contrib.CC01.CFK.ContainerZeroContinuityStatement)
    (hLaplace : SFLean.Full.Contrib.CC01.CFK.ContainerLaplaceWeakStatement)
    (hGauss : SFLean.Full.Contrib.CC01.Rot.GaussianTaylorLimitStatement)
    (hWeak : SFLean.Full.Contrib.CC01.Rot.SymmetricWeakEigenStatement) :
    SFLean.Full.Challenge.V2.NCRI.NCRIChallengeStatement :=
  ncri_challenge_cfk hModel hZero hLaplace
    (SFLean.Full.Contrib.CC01.Rot.rotating_trace_of_leaves hGauss hWeak)

end SFLean.Full.Contrib.CC01.NCRIClose
