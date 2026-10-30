module

public import SFLean.Full.Contrib.CC01.NCRIClose.CloseCurrent7
public import SFLean.Full.Contrib.CC01.Model.Row.JointSolution
public import SFLean.W.CC01.CFK.BufferedEnergyLift

@[expose] public section

/-! NCRI combined closure: every leaf is proved except the container Feynman–Kac foundation, stated as
the killed energy-domain inclusion (equivalently the buffered energy approximation). -/
namespace SFLean.Full.Contrib.CC01.NCRIClose
open SFLean.Full.Contrib.CC01.Model

/-- NCRI from the single killed energy-domain inclusion for arbitrary bounded open containers. -/
theorem ncri_challenge_of_energy_domain
    (hEnergy : SFLean.Full.Contrib.CC01.CFK.ContainerKilledEnergyDomainStatement) :
    SFLean.Full.Challenge.V2.NCRI.NCRIChallengeStatement :=
  ncri_challenge_current7 Row.row_bounds hEnergy

/-- The same from the equivalent buffered energy approximation. -/
theorem ncri_challenge_of_buffered_approximation
    (hBuffer : SFLean.Full.Contrib.CC01.CFK.ContainerBufferedEnergyApproximationStatement) :
    SFLean.Full.Challenge.V2.NCRI.NCRIChallengeStatement :=
  ncri_challenge_of_energy_domain
    (SFLean.Full.W.CC01.CFK.killedEnergyDomain_of_buffered_approximation hBuffer)

end SFLean.Full.Contrib.CC01.NCRIClose
