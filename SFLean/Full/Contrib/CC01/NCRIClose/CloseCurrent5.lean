module

public import SFLean.Full.Contrib.CC01.Model.Route.CloseSelected
public import SFLean.W.CC01.Rot.EndpointFinish

@[expose] public section

/-! NCRI combined closure through the internally re-selected route constants (no area-moment leaf)
and the proved rotating trace: five leaves. -/
namespace SFLean.Full.Contrib.CC01.NCRIClose
open SFLean.Full.Contrib.CC01.Model

theorem ncri_challenge_current5
    (hRefresh : Move.RefreshMeasurableStatement)
    (hPhysical : Move.PhysicalSupportStatement)
    (hRows : Concrete.RowBoundsStatement)
    (hLift : SFLean.Full.Contrib.CC01.CFK.ContainerCoreLaplaceLiftStatement)
    (hGen : SFLean.Full.Contrib.CC01.CFK.ContainerSmoothWeakGeneratorStatement) :
    SFLean.Full.Challenge.V2.NCRI.NCRIChallengeStatement :=
  Route.ncri_challenge_selected hRefresh hPhysical hRows hLift hGen
    SFLean.Full.W.CC01.Rot.endpointGradientLimit_holds

end SFLean.Full.Contrib.CC01.NCRIClose
