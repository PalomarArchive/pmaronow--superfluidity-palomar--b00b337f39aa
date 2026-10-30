module

public import SFLean.Full.Contrib.CC01.NCRIClose.CloseCore
public import SFLean.Full.Contrib.CC01.Model.Concrete.Solution

@[expose] public section

/-! NCRI combined closure at the finest current leaves: the nine obligations about the constructed
container model `Model.Concrete.F`, the two container Laplace/generator core leaves and the two
rotating-trace leaves. -/
namespace SFLean.Full.Contrib.CC01.NCRIClose
open SFLean.Full.Contrib.CC01.Model

theorem ncri_challenge_fine
    (hSingle : SingleVulnerableStatement Concrete.F)
    (hRoute : RouteCodingStatement Concrete.F)
    (hReject : RouteRejectionStatement Concrete.F)
    (hMoment : RouteMomentStatement Concrete.F)
    (hMove : MoveProjectionStatement Concrete.F)
    (hSupport : MoveSupportStatement Concrete.F)
    (hRouteArea : RouteAreaStatement Concrete.F)
    (hRows : Concrete.RowBoundsStatement)
    (hRowRate : RowRateStatement Concrete.F)
    (hLift : SFLean.Full.Contrib.CC01.CFK.ContainerCoreLaplaceLiftStatement)
    (hGen : SFLean.Full.Contrib.CC01.CFK.ContainerSmoothWeakGeneratorStatement)
    (hGauss : SFLean.Full.Contrib.CC01.Rot.GaussianTaylorLimitStatement)
    (hWeak : SFLean.Full.Contrib.CC01.Rot.SymmetricWeakEigenStatement) :
    SFLean.Full.Challenge.V2.NCRI.NCRIChallengeStatement :=
  ncri_challenge_core
    (model_family_of_obligations hSingle hRoute hReject hMoment hMove hSupport hRouteArea hRows
      hRowRate)
    hLift hGen hGauss hWeak

end SFLean.Full.Contrib.CC01.NCRIClose
