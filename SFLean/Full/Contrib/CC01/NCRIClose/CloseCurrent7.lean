module

public import SFLean.Full.Contrib.CC01.NCRIClose.CloseCurrent6
public import SFLean.Full.Contrib.CC01.Model.Move.RefreshBorel
public import SFLean.Full.Contrib.CC01.Model.Move.Solution

@[expose] public section

/-! NCRI combined closure with the move obligations proved: two leaves remain, the row bounds of the
constructed container model and the killed energy-domain identification. -/
namespace SFLean.Full.Contrib.CC01.NCRIClose
open SFLean.Full.Contrib.CC01.Model

theorem ncri_challenge_current7
    (hRows : Concrete.RowBoundsStatement)
    (hEnergy : SFLean.Full.Contrib.CC01.CFK.ContainerKilledEnergyDomainStatement) :
    SFLean.Full.Challenge.V2.NCRI.NCRIChallengeStatement :=
  ncri_challenge_current6 Move.refresh_measurable Move.physical_support hRows hEnergy

end SFLean.Full.Contrib.CC01.NCRIClose
