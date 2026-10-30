module

public import SFLean.Full.Magnetic.GraphDetailNodes
public import SFLean.W.OPW001.NamedLaw
public import OAI.Analysis.HardSphere.Operators.FreeTransition

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX052
open SFLean.Full.Defs SFLean.Full.Magnetic

theorem freeLaw_eq_donor (p : Problem) (t : ℝ) :
    freeLaw p t = OAI.HardSphere.freePathLaw p.N p.M t := by
  unfold freeLaw OAI.HardSphere.freePathLaw
  rw [SFLean.Full.W.OPW001.OAINamedLawStatement_holds p.N p.M]
  rfl

theorem endpoint_preserving (p : Problem) (t : ℝ) (s : Paths.Time) :
    MeasurePreserving (fun x : Path p => x s) (freeLaw p t)
      (Operators.torusLaw p.N p.M) := by
  rw [freeLaw_eq_donor, SFLean.Full.W.OPW001.OAINamedLawStatement_holds p.N p.M]
  exact OAI.HardSphere.freePathLaw_marginal p.N p.M t s

def endpointPull (p : Problem) (t : ℝ) (s : Paths.Time) :
    Hilbert p →ₗᵢ[ℂ] Lp ℂ 2 (freeLaw p t) :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : Path p => x s) (endpoint_preserving p t s)

theorem endpointPull_ae (p : Problem) (t : ℝ) (s : Paths.Time) (u : Hilbert p) :
    endpointPull p t s u =ᵐ[freeLaw p t] fun x => u (x s) :=
  Lp.coeFn_compMeasurePreserving u (endpoint_preserving p t s)

def freeOperator (p : Problem) (t : ℝ) : Hilbert p →L[ℂ] Hilbert p :=
  (endpointPull p t Paths.zeroTime).toContinuousLinearMap.adjoint ∘L
    (endpointPull p t Paths.oneTime).toContinuousLinearMap

theorem freeOperator_norm (p : Problem) (t : ℝ) : ‖freeOperator p t‖ ≤ 1 := by
  unfold freeOperator
  have h0 := (endpointPull p t Paths.zeroTime).norm_toContinuousLinearMap_le
  have h1 := (endpointPull p t Paths.oneTime).norm_toContinuousLinearMap_le
  calc
    _ ≤ ‖(endpointPull p t Paths.zeroTime).toContinuousLinearMap.adjoint‖ *
        ‖(endpointPull p t Paths.oneTime).toContinuousLinearMap‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 1 := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact mul_le_mul h0 h1 (norm_nonneg _) zero_le_one
    _ = 1 := mul_one 1

theorem freeOperator_pairing (p : Problem) (t : ℝ) (u v : Hilbert p) :
    Integrable (fun x : Path p => star (u (x Paths.zeroTime)) * v (x Paths.oneTime))
      (freeLaw p t) ∧
    inner ℂ u (freeOperator p t v) =
      ∫ x, star (u (x Paths.zeroTime)) * v (x Paths.oneTime) ∂freeLaw p t := by
  refine ⟨((Lp.memLp u).comp_measurePreserving (endpoint_preserving p t Paths.zeroTime)).star.integrable_mul
    ((Lp.memLp v).comp_measurePreserving (endpoint_preserving p t Paths.oneTime)), ?_⟩
  rw [freeOperator, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    L2.inner_def]
  apply integral_congr_ae
  filter_upwards [endpointPull_ae p t Paths.zeroTime u,
    endpointPull_ae p t Paths.oneTime v] with x h0 h1
  change inner ℂ ((endpointPull p t Paths.zeroTime) u x)
    ((endpointPull p t Paths.oneTime) v x) = _
  rw [h0, h1, RCLike.inner_apply, mul_comm]
  rfl

theorem freeTransition_eq (p : Problem) {t : ℝ} (ht : 0 ≤ t) :
    transition (freeProblem p) t = freeOperator p t := by
  have hspec : TransitionSpec (freeProblem p) t (freeOperator p t) := by
    constructor
    · intro u v
      have hm (x : Path p) : multiplier (freeProblem p) t x = 1 := by
        have hs : x ∈ survival (freeProblem p) := fun _ => Set.mem_univ _
        dsimp only [multiplier]
        rw [indicator_of_mem hs]
        simp [freeProblem, potentialIntegral]
      have hpair : pathPairing (freeProblem p) t u v =
          fun x : Path p => star (u (x Paths.zeroTime)) * v (x Paths.oneTime) := by
        funext x
        simp only [pathPairing, hm, mul_one]
        rfl
      change Integrable (pathPairing (freeProblem p) t u v) (freeLaw p t) ∧
        inner ℂ u (freeOperator p t v) = ∫ x, pathPairing (freeProblem p) t u v x ∂freeLaw p t
      rw [hpair]
      exact freeOperator_pairing p t u v
    · change ‖freeOperator p t‖ ≤ Real.exp (0 * t)
      rw [zero_mul, Real.exp_zero]
      exact freeOperator_norm p t
  have hselected : TransitionSpec (freeProblem p) t (transition (freeProblem p) t) := by
    simpa only [transition, max_eq_right ht] using Classical.epsilon_spec (Exists.intro _ hspec)
  exact pathPairing_unique (freeProblem p) t _ _ hselected.1 hspec.1

theorem heatDefect_nonneg (p : Problem) {t : ℝ} (ht : 0 ≤ t) (u : Hilbert p) :
    0 ≤ heatDefect p t u := by
  rw [heatDefect, freeTransition_eq p ht]
  have h := re_inner_le_norm (𝕜 := ℂ) u (freeOperator p t u)
  have hn := (freeOperator p t).le_opNorm u
  have hb := mul_le_mul_of_nonneg_right (freeOperator_norm p t) (norm_nonneg u)
  have hi := mul_le_mul_of_nonneg_left (hn.trans (by simpa using hb)) (norm_nonneg u)
  change (inner ℂ u (freeOperator p t u)).re ≤ _ at h
  apply sub_nonneg.mpr
  convert h.trans hi using 1
  ring

theorem buffered_subset (p : Problem) (n : ℕ) : buffered p n ⊆ p.domain := by
  intro X hX
  by_contra h
  have hz : Metric.infDist X p.domainᶜ = 0 := Metric.infDist_zero_of_mem h
  have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
  change (1 : ℝ) / ((n : ℝ) + 1) < Metric.infDist X p.domainᶜ at hX
  linarith

theorem buffered_valid (p : Problem) (hp : Valid p) (n : ℕ) :
    Valid (bufferedProblem p n) := by
  rcases hp with ⟨hN, ho, hc, hm, hb, hV, hr, hR⟩
  refine ⟨hN, ?_, (closure_mono (buffered_subset p n)).trans hc, hm, hb, hV, hr, ?_⟩
  · exact isOpen_lt continuous_const (Metric.continuous_infDist_pt _)
  · intro X hX i
    exact hR X (buffered_subset p n hX) i

end SFLean.Full.W.MGX052
