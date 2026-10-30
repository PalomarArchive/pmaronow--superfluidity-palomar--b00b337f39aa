module

public import SFLean.Full.Contrib.CC01.Rot.CentralPhase

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.CC01.Rot
open SFLean.Full.Defs SFLean.Full.Magnetic SFLean.Full.W

attribute [local irreducible] freePhase liftedFreePath coordinateWiener

def endpointFirstAverage (p : Problem) (d : Paths.Direction p.N) (t : ℝ)
    (f : State p → ℂ) (X : State p) : ℂ :=
  ∫ w, (w d Paths.oneTime : ℂ) *
    f (Paths.projectConfiguration p.N p.M (liftedFreePath p t X w Paths.oneTime))
      ∂coordinateWiener p.N

/-- A scalar Gaussian endpoint first-moment limit; no stochastic area occurs here. -/
def EndpointGradientLimitStatement : Prop :=
  ∀ p, Regular p → ∀ f, Test p f → ∀ d : Paths.Direction p.N,
    Tendsto (fun t : ℝ => (Real.sqrt (2*t)/t) •
      toL2 (Operators.torusLaw p.N p.M) (endpointFirstAverage p d t f))
      (𝓝[>] 0) (𝓝 ((2 : ℂ) • toL2 (Operators.torusLaw p.N p.M)
        (Operators.torusDerivative p.N p.M f d)))

theorem endpointTest_memLp {p : Problem} {f : State p → ℂ} (hf : Test p f)
    (t : ℝ) (X : State p) :
    MemLp (fun w => f (Paths.projectConfiguration p.N p.M
      (liftedFreePath p t X w Paths.oneTime))) 2 (coordinateWiener p.N) := by
  letI := MGX047.probability_coordinateWiener p.N
  let fc : C(State p, ℂ) := ⟨f, MGX048.test_continuous hf⟩
  apply MemLp.of_bound ((((MGX048.test_continuous hf).measurable.comp
    (MGX047.measurable_endpoint p t)).comp
      ((measurable_const (a := X)).prodMk measurable_id)).aestronglyMeasurable) ‖fc‖
  exact Eventually.of_forall fun w => ContinuousMap.norm_coe_le_norm fc _

theorem endpointFirstIntegrand_integrable {p : Problem} {f : State p → ℂ} (hf : Test p f)
    (d : Paths.Direction p.N) (t : ℝ) (X : State p) :
    Integrable (fun w => (w d Paths.oneTime : ℂ) *
      f (Paths.projectConfiguration p.N p.M (liftedFreePath p t X w Paths.oneTime)))
      (coordinateWiener p.N) :=
  (endpoint_coordinate_memLp p.N d).ofReal.integrable_mul (endpointTest_memLp hf t X)

theorem endpointFirstAverage_memLp {p : Problem} {f : State p → ℂ} (hf : Test p f)
    (d : Paths.Direction p.N) (t : ℝ) :
    MemLp (endpointFirstAverage p d t f) 2 (Operators.torusLaw p.N p.M) := by
  letI := MGX047.finite_torusLaw p
  letI := MGX047.probability_coordinateWiener p.N
  let fc : C(State p, ℂ) := ⟨f, MGX048.test_continuous hf⟩
  have hi := (endpoint_coordinate_memLp p.N d).integrable (by norm_num)
  have hm : Measurable (endpointFirstAverage p d t f) := by
    have h := ((((ContinuousMap.measurable_eval Paths.oneTime).comp
      (measurable_pi_apply d)).comp measurable_snd).complex_ofReal).mul
      ((MGX048.test_continuous hf).measurable.comp (MGX047.measurable_endpoint p t))
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  apply MemLp.of_bound hm.aestronglyMeasurable ((∫ w, ‖w d Paths.oneTime‖
    ∂coordinateWiener p.N)*‖fc‖)
  exact Eventually.of_forall fun X => by
    calc
      _ ≤ ∫ w, ‖w d Paths.oneTime‖*‖fc‖ ∂coordinateWiener p.N := by
        apply norm_integral_le_of_norm_le (hi.norm.mul_const ‖fc‖)
        exact Eventually.of_forall fun w => by
          rw [norm_mul, Complex.norm_real]
          exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm fc _) (norm_nonneg _)
      _ = _ := integral_mul_const _ _

theorem linearPhase_split {p : Problem} {f : State p → ℂ} (hf : Test p f)
    {t : ℝ} (ht : 0 < t) :
    phaseAverage p 1 t f = (2*t) • centralAverage p t f +
      Real.sqrt (2*t) • (fun X => ∑ d : Paths.Direction p.N,
        (coefficient p X d : ℂ) * endpointFirstAverage p d t f X) := by
  funext X
  letI := MGX047.probability_coordinateWiener p.N
  have hc := (MGX047.memLp_centralPhase MGX019.N7FreeMomentStatement_holds p).ofReal.integrable_mul
    (endpointTest_memLp hf t X)
  change Integrable (fun w => (MGX047.centralPhase p w : ℂ) *
    f (Paths.projectConfiguration p.N p.M (liftedFreePath p t X w Paths.oneTime)))
    (coordinateWiener p.N) at hc
  have hi (d : Paths.Direction p.N) := (endpointFirstIntegrand_integrable hf d t X).const_mul
    (coefficient p X d : ℂ)
  have hsum := integrable_finsetSum Finset.univ (fun d _ => hi d)
  calc
    _ = ∫ w, ((2*t : ℝ) : ℂ) * ((MGX047.centralPhase p w : ℂ) *
        f (Paths.projectConfiguration p.N p.M (liftedFreePath p t X w Paths.oneTime))) +
        (Real.sqrt (2*t) : ℂ) * (∑ d : Paths.Direction p.N,
          (coefficient p X d : ℂ) * ((w d Paths.oneTime : ℂ) *
            f (Paths.projectConfiguration p.N p.M (liftedFreePath p t X w Paths.oneTime))))
        ∂coordinateWiener p.N := by
      apply integral_congr_ae
      filter_upwards [MGX047.freePhase_scaling MGX014.N3ConvergenceStatement_holds p,
        endpointPhase_eq_linear p X] with w hw he
      change (freePhase p t X w : ℂ)^1 * _ = _
      rw [hw t ht X, ← endpointPhase, he]
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum, pow_one,
        add_mul, mul_assoc, Finset.sum_mul]
    _ = _ := by
      have hs := integral_add (hc.const_mul ((2*t : ℝ) : ℂ))
        (hsum.const_mul (Real.sqrt (2*t) : ℂ))
      rw [hs, integral_const_mul, integral_const_mul, integral_finsetSum _ (fun d _ => hi d)]
      simp only [integral_const_mul, centralAverage, endpointFirstAverage, Pi.add_apply,
        Pi.smul_apply, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_eq_complex_ofReal]

end SFLean.Full.Contrib.CC01.Rot
