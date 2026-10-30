module

public import SFLean.Full.Contrib.CC01.NCRIClose.CloseCurrent2
public import SFLean.Full.Contrib.CC01.Model.Move.Assembly
public import SFLean.Full.Contrib.CC01.Model.Move.Support
public import SFLean.Full.Contrib.CC01.Model.Move.Mixture

@[expose] public section

/-! NCRI combined closure with the three move obligations reduced to refresh-family measurability and
physical support: seven leaves. -/
namespace SFLean.Full.Contrib.CC01.NCRIClose
open SFLean.Full.Contrib.CC01.Model

theorem ncri_challenge_current3
    (hAreaMoment : Route.AreaMomentExtensionStatement)
    (hRefresh : Move.RefreshMeasurableStatement)
    (hPhysical : Move.PhysicalSupportStatement)
    (hRows : Concrete.RowBoundsStatement)
    (hLift : SFLean.Full.Contrib.CC01.CFK.ContainerCoreLaplaceLiftStatement)
    (hGen : SFLean.Full.Contrib.CC01.CFK.ContainerSmoothWeakGeneratorStatement)
    (hEndpoint : SFLean.Full.Contrib.CC01.Rot.EndpointGradientLimitStatement) :
    SFLean.Full.Challenge.V2.NCRI.NCRIChallengeStatement :=
  ncri_challenge_current2 hAreaMoment
    (Move.move_projection_of_refresh_measurable Route.route_coding hRefresh)
    (Move.move_support_of_physical_support hRefresh hPhysical)
    (Move.route_area_of_refresh_measurable hRefresh) hRows hLift hGen hEndpoint

end SFLean.Full.Contrib.CC01.NCRIClose
