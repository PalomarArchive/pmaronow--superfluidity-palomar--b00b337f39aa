module

public import SFLean.Full.Contrib.CC01.NCRIClose.CloseCurrent
public import SFLean.Full.Contrib.CC01.Model.Row.Single
public import SFLean.Full.Contrib.CC01.Model.Row.Rate

@[expose] public section

/-! NCRI combined closure with the single-group vulnerable tail proved and the row rate derived from
the row bounds: eight leaves. -/
namespace SFLean.Full.Contrib.CC01.NCRIClose
open SFLean.Full.Contrib.CC01.Model

theorem ncri_challenge_current2
    (hAreaMoment : Route.AreaMomentExtensionStatement)
    (hMove : MoveProjectionStatement Concrete.F)
    (hSupport : MoveSupportStatement Concrete.F)
    (hRouteArea : RouteAreaStatement Concrete.F)
    (hRows : Concrete.RowBoundsStatement)
    (hLift : SFLean.Full.Contrib.CC01.CFK.ContainerCoreLaplaceLiftStatement)
    (hGen : SFLean.Full.Contrib.CC01.CFK.ContainerSmoothWeakGeneratorStatement)
    (hEndpoint : SFLean.Full.Contrib.CC01.Rot.EndpointGradientLimitStatement) :
    SFLean.Full.Challenge.V2.NCRI.NCRIChallengeStatement :=
  ncri_challenge_current Row.single_vulnerable hAreaMoment hMove hSupport hRouteArea hRows
    (Row.row_rate_of_bounds hRows) hLift hGen hEndpoint

end SFLean.Full.Contrib.CC01.NCRIClose
