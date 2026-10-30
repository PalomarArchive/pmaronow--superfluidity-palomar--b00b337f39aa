module

public import SFLean.W.MGX104.ZeroTime
public import OAI.Analysis.HardSphere.Geometry.ConfigurationPath
public import OAI.Analysis.HardSphere.Bridges.NormalizedPrefix
public import OAI.Analysis.HardSphere.Operators.FreeTransition
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX104
open SFLean.Full SFLean.Full.Defs SFLean.Full.Magnetic

theorem circleLaw_eq_donor (M : Paths.Length) :
    Operators.circleLaw M = (MeasureSpace.volume : Measure (AddCircle M.val)) := by
  have : Fact (0 < M.val) := ⟨M.property⟩
  simpa only [Operators.circleLaw, Operators.realLebesgue,
    (stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume,
    restrict_Ico_eq_restrict_Ioc, zero_add] using
    (AddCircle.measurePreserving_mk M.val 0).map_eq

theorem torusLaw_eq_donor (N : ℕ) (M : Paths.Length) :
    Operators.torusLaw N M =
      (MeasureSpace.volume : Measure (OAI.HardSphere.Configuration N M)) := by
  simp only [Operators.torusLaw, circleLaw_eq_donor]
  rfl

theorem coordinateWiener_eq_donor (N : ℕ) :
    coordinateWiener N = OAI.HardSphere.coordinateWiener N := rfl

theorem trajectory_eq_donor (p : Problem) (t : ℝ)
    (w : Paths.Direction p.N → C(Paths.Time, ℝ)) (X : State p) :
    trajectory p t w X = OAI.HardSphere.freeTrajectory p.N p.M t w X := rfl

theorem freeLaw_eq_donor (p : Problem) (t : ℝ) :
    freeLaw p t = OAI.HardSphere.freePathLaw p.N p.M t := by
  simp only [freeLaw, torusLaw_eq_donor, coordinateWiener_eq_donor,
    trajectory_eq_donor, OAI.HardSphere.freePathLaw]

theorem endpoint_preserving (p : Problem) (t : ℝ) (s : Paths.Time) :
    MeasurePreserving (fun x : Path p => x s) (freeLaw p t)
      (Operators.torusLaw p.N p.M) := by
  rw [freeLaw_eq_donor, torusLaw_eq_donor]
  exact OAI.HardSphere.freePathLaw_marginal p.N p.M t s

theorem wiener_spec : N2WienerStatement := by
  intro N
  rw [coordinateWiener_eq_donor]
  refine ⟨inferInstance, ?_⟩
  exact OAI.HardSphere.coordinateWiener_initial_zero N

def domainCut (p : Problem) (hp : Valid p) (f : Hilbert p) : Hilbert p :=
  ((Lp.memLp f).indicator hp.2.1.measurableSet).toLp (p.domain.indicator f)

theorem domainCut_ae (p : Problem) (hp : Valid p) (f : Hilbert p) :
    (domainCut p hp f : State p → ℂ) =ᵐ[Operators.torusLaw p.N p.M]
      p.domain.indicator f := MemLp.coeFn_toLp _

theorem domainCut_inner (p : Problem) (hp : Valid p) (f g : Hilbert p) :
    inner ℂ (domainCut p hp f) g = inner ℂ f (domainCut p hp g) := by
  classical
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [domainCut_ae p hp f, domainCut_ae p hp g] with X hf hg
  rw [hf, hg]
  by_cases hX : X ∈ p.domain <;> simp [hX]

theorem pathPairing_cut_left (p : Problem) (hp : Valid p) (t : ℝ)
    (f g : Hilbert p) :
    pathPairing p t (domainCut p hp f) g =ᵐ[freeLaw p t] pathPairing p t f g := by
  classical
  filter_upwards [(endpoint_preserving p t Paths.zeroTime).quasiMeasurePreserving.ae
    (domainCut_ae p hp f)] with x hx
  unfold pathPairing
  rw [hx]
  by_cases hs : x ∈ survival p
  · rw [Set.indicator_of_mem (hs Paths.zeroTime)]
  · simp [multiplier, hs]

theorem pathPairing_cut_right (p : Problem) (hp : Valid p) (t : ℝ)
    (f g : Hilbert p) :
    pathPairing p t f (domainCut p hp g) =ᵐ[freeLaw p t] pathPairing p t f g := by
  classical
  filter_upwards [(endpoint_preserving p t Paths.oneTime).quasiMeasurePreserving.ae
    (domainCut_ae p hp g)] with x hx
  unfold pathPairing
  rw [hx]
  by_cases hs : x ∈ survival p
  · rw [Set.indicator_of_mem (hs Paths.oneTime)]
  · simp [multiplier, hs]

theorem transition_cut_input (hconstruction : N8ConstructionStatement)
    (p : Problem) (hp : Valid p) (t : ℝ) (ht : 0 ≤ t) (f : Hilbert p) :
    transition p t (domainCut p hp f) = transition p t f := by
  apply ext_inner_left ℂ
  intro u
  rw [((hconstruction p hp t ht).1 u (domainCut p hp f)).2,
    ((hconstruction p hp t ht).1 u f).2]
  exact integral_congr_ae (pathPairing_cut_right p hp t u f)

theorem transition_cut_output (hconstruction : N8ConstructionStatement)
    (p : Problem) (hp : Valid p) (t : ℝ) (ht : 0 ≤ t) (f : Hilbert p) :
    domainCut p hp (transition p t f) = transition p t f := by
  apply ext_inner_left ℂ
  intro u
  rw [← domainCut_inner,
    ((hconstruction p hp t ht).1 (domainCut p hp u) f).2,
    ((hconstruction p hp t ht).1 u f).2]
  exact integral_congr_ae (pathPairing_cut_left p hp t u f)

theorem transition_zero_eq_cut (hconstruction : N8ConstructionStatement)
    (p : Problem) (hp : Valid p) (f : Hilbert p) :
    transition p 0 f = domainCut p hp f := by
  apply Lp.ext
  exact (N8ZeroTimeStatement_holds hconstruction wiener_spec p hp f).trans
    (domainCut_ae p hp f).symm

theorem transition_comp_zero_left (hconstruction : N8ConstructionStatement)
    (p : Problem) (hp : Valid p) (t : ℝ) (ht : 0 ≤ t) :
    (transition p 0).comp (transition p t) = transition p t := by
  apply ContinuousLinearMap.ext
  intro f
  change transition p 0 (transition p t f) = transition p t f
  rw [transition_zero_eq_cut hconstruction p hp,
    transition_cut_output hconstruction p hp t ht]

theorem transition_comp_zero_right (hconstruction : N8ConstructionStatement)
    (p : Problem) (hp : Valid p) (t : ℝ) (ht : 0 ≤ t) :
    (transition p t).comp (transition p 0) = transition p t := by
  apply ContinuousLinearMap.ext
  intro f
  change transition p t (transition p 0 f) = transition p t f
  rw [transition_zero_eq_cut hconstruction p hp,
    transition_cut_input hconstruction p hp t ht]

theorem semigroup_of_zero (hconstruction : N8ConstructionStatement)
    (p : Problem) (hp : Valid p) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hz : s = 0 ∨ t = 0) :
    transition p (s + t) = (transition p s).comp (transition p t) := by
  rcases hz with rfl | rfl
  · simpa only [zero_add] using (transition_comp_zero_left hconstruction p hp t ht).symm
  · simpa only [add_zero] using (transition_comp_zero_right hconstruction p hp s hs).symm

end SFLean.Full.W.MGX104
