module

public import SFLean.W.ARM1801.CellTransport

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace SFLean.Full.W.ARM1801

open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.ARM1801
open SFLean.Full.Operators (scalar gradient torusLaw)

theorem InsertionGradientRuleStatement_holds : InsertionGradientRuleStatement := by
  intro L _hL r w j u v hr hw hu hv hrel
  obtain ⟨K, hK⟩ := quotientMultiplier_lift_lipschitz (j := j) hr w hw
  let U := cellNamedJet j L u
  let V := cellNamedJet (j+1) L v
  let Φ := quotientMultiplier (j := j) L r w
  let I := liftInsertion Φ hK U
  have hI : SFLean.Full.Normal.HasWeakGradient (j+1) L
      (fun Z => scalar U (SFLean.Full.Normal.tailConfiguration Z) * Φ Z) (gradient I) :=
    liftInsertion_weak_of_donor hK (cellJet_donor_domain hu)
  have hV : SFLean.Full.Normal.HasWeakGradient (j+1) L
      (fun Z => scalar U (SFLean.Full.Normal.tailConfiguration Z) * Φ Z) (gradient V) :=
    SFLean.Full.W.NIX024.hasWeakGradient_congr_ae (insertionRelation_named hrel)
      (cellNamedJet_weak hv)
  have heq : gradient V = gradient I :=
    SFLean.Full.W.NIX024.WeakGradientUniqueStatement_holds (j+1) L _ _ _ hV hI
  have hnew := ae_all_iff.mpr (fun c : Fin 3 => liftInsertion_zero_ae hK U c)
  have hold := ae_all_iff.mpr (fun q : Direction j => liftInsertion_succ_ae hK U q.1 q.2)
  have hp : ∀ᵐ Z ∂torusLaw (j+1) L,
      (∀ c : Fin 3, gradient V (0,c) Z = scalar U (SFLean.Full.Normal.tailConfiguration Z) *
        SFLean.Full.Operators.torusDerivative (j+1) L Φ (0,c) Z) ∧
      (∀ q : Direction j, gradient V (q.1.succ,q.2) Z =
        gradient U q (SFLean.Full.Normal.tailConfiguration Z) * Φ Z +
          scalar U (SFLean.Full.Normal.tailConfiguration Z) *
            SFLean.Full.Operators.torusDerivative (j+1) L Φ (q.1.succ,q.2) Z) := by
    filter_upwards [hnew, hold] with Z hn ho
    rw [heq]
    exact ⟨hn, ho⟩
  have ht := (SFLean.Full.W.ARM18.tail_quasiPreserving L j).ae (cellNamedJet_project_ae u)
  filter_upwards [(namedProject_preserving (j+1) L).quasiMeasurePreserving.ae hp,
    cellNamedJet_project_ae v, ht] with Y hY hvY huY
  constructor
  · intro c
    have h := hY.1 c
    change gradient V (0,c) (OAI.HardSphere.project (j+1) L Y) =
      scalar U (OAI.HardSphere.project j L (Fin.tail Y)) *
        SFLean.Full.Operators.torusDerivative (j+1) L (quotientMultiplier L r w) (0,c)
          (OAI.HardSphere.project (j+1) L Y) at h
    rw [hvY.2 (0,c), huY.1, quotientMultiplier_derivative r w hw] at h
    exact h
  · intro q
    have h := hY.2 q
    change gradient V (q.1.succ,q.2) (OAI.HardSphere.project (j+1) L Y) =
      gradient U q (OAI.HardSphere.project j L (Fin.tail Y)) *
        quotientMultiplier L r w (OAI.HardSphere.project (j+1) L Y) +
      scalar U (OAI.HardSphere.project j L (Fin.tail Y)) *
        SFLean.Full.Operators.torusDerivative (j+1) L (quotientMultiplier L r w)
          (q.1.succ,q.2) (OAI.HardSphere.project (j+1) L Y) at h
    rw [hvY.2 (q.1.succ,q.2), huY.2 q, huY.1,
      quotientMultiplier_project r w hw, quotientMultiplier_derivative r w hw] at h
    simpa only [mul_comm] using h

end SFLean.Full.W.ARM1801
