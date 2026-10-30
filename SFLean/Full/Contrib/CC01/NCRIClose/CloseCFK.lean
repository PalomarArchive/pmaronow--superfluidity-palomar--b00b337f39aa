module

public import SFLean.Full.Contrib.CC01.NCRIClose.Close3
public import SFLean.W.CC01.CFK.Assembly

@[expose] public section

/-! NCRI combined closure with container Feynman–Kac reduced to its two semigroup leaves
(zero-time strong continuity and the weak Laplace/resolvent identity). -/
namespace SFLean.Full.Contrib.CC01.NCRIClose

theorem ncri_challenge_cfk
    (hModel : SFLean.Full.Contrib.CC01.NCRI.ModelFamilyStatement)
    (hZero : SFLean.Full.Contrib.CC01.CFK.ContainerZeroContinuityStatement)
    (hLaplace : SFLean.Full.Contrib.CC01.CFK.ContainerLaplaceWeakStatement)
    (hRotation : SFLean.Full.Fix2.OP.ContainerRotatingDiagonalTraceStatementV2) :
    SFLean.Full.Challenge.V2.NCRI.NCRIChallengeStatement :=
  ncri_challenge_three hModel
    (SFLean.Full.W.CC01.CDT.heatKernel_iff_eigenfunctions.1
      (SFLean.Full.W.CC01.CFK.containerHeatKernel_of_variational_leaves hZero hLaplace))
    hRotation

end SFLean.Full.Contrib.CC01.NCRIClose
