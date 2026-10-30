module

public import SFLean.Full.Contrib.CC01.NCRIClose.CloseCurrent5
public import SFLean.W.CC01.CFK.KilledGenerator
public import SFLean.W.CC01.CFK.EnergyLift

@[expose] public section

/-! NCRI combined closure with the container smooth generator proved and the Laplace lift reduced to
the killed energy-domain identification: four leaves. -/
namespace SFLean.Full.Contrib.CC01.NCRIClose
open SFLean.Full.Contrib.CC01.Model

theorem ncri_challenge_current6
    (hRefresh : Move.RefreshMeasurableStatement)
    (hPhysical : Move.PhysicalSupportStatement)
    (hRows : Concrete.RowBoundsStatement)
    (hEnergy : SFLean.Full.Contrib.CC01.CFK.ContainerKilledEnergyDomainStatement) :
    SFLean.Full.Challenge.V2.NCRI.NCRIChallengeStatement :=
  ncri_challenge_current5 hRefresh hPhysical hRows
    (SFLean.Full.W.CC01.CFK.coreLaplaceLift_of_killedEnergyDomain hEnergy)
    SFLean.Full.W.CC01.CFK.smoothWeakGenerator_holds

end SFLean.Full.Contrib.CC01.NCRIClose
