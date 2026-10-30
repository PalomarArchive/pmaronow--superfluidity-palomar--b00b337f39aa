module

public import SFLean.Full.Contrib.CC01.NCRIClose.CloseFine
public import SFLean.Full.Contrib.CC01.Model.Route.Coding
public import SFLean.Full.Contrib.CC01.Model.Route.Rejection
public import SFLean.Full.Contrib.CC01.Model.Route.Moment
public import SFLean.Full.Contrib.CC01.Rot.LinearReduction
public import SFLean.W.CC01.Rot.SymmetricWeak

@[expose] public section

/-! NCRI combined closure with every proved leaf discharged (route coding and rejection, the
symmetric weak eigen-extension) and the remaining leaves at their finest current form. -/
namespace SFLean.Full.Contrib.CC01.NCRIClose
open SFLean.Full.Contrib.CC01.Model

theorem ncri_challenge_current
    (hSingle : SingleVulnerableStatement Concrete.F)
    (hAreaMoment : Route.AreaMomentExtensionStatement)
    (hMove : MoveProjectionStatement Concrete.F)
    (hSupport : MoveSupportStatement Concrete.F)
    (hRouteArea : RouteAreaStatement Concrete.F)
    (hRows : Concrete.RowBoundsStatement)
    (hRowRate : RowRateStatement Concrete.F)
    (hLift : SFLean.Full.Contrib.CC01.CFK.ContainerCoreLaplaceLiftStatement)
    (hGen : SFLean.Full.Contrib.CC01.CFK.ContainerSmoothWeakGeneratorStatement)
    (hEndpoint : SFLean.Full.Contrib.CC01.Rot.EndpointGradientLimitStatement) :
    SFLean.Full.Challenge.V2.NCRI.NCRIChallengeStatement :=
  ncri_challenge_fine hSingle Route.route_coding Route.route_rejection
    (Route.route_moment_of_extension hAreaMoment) hMove hSupport hRouteArea hRows hRowRate hLift hGen
    (SFLean.Full.Contrib.CC01.Rot.gaussianTaylorLimit_of_endpointGradient hEndpoint)
    SFLean.Full.W.CC01.Rot.symmetricWeakEigen_holds

end SFLean.Full.Contrib.CC01.NCRIClose
