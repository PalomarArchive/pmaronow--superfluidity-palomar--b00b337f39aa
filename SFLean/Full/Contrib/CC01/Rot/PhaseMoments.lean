module

public import SFLean.Full.Contrib.CC01.Rot.GaussianLimit
public import SFLean.W.MGX048.ZeroField

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.CC01.Rot
open SFLean.Full.Defs SFLean.Full.Magnetic SFLean.Full.W

attribute [local irreducible] freePhase liftedFreePath coordinateWiener

/-- The first and second phase moments against the same endpoint observable. -/
def phaseAverage (p : Problem) (m : ℕ) (t : ℝ) (f : State p → ℂ) (X : State p) : ℂ :=
  ∫ w, (freePhase p t X w : ℂ)^m *
    f (Paths.projectConfiguration p.N p.M (liftedFreePath p t X w Paths.oneTime))
      ∂coordinateWiener p.N

theorem phase_power_bound (a : ℝ) {m : ℕ} (hm : m = 1 ∨ m = 2) :
    ‖(a : ℂ)^m‖ ≤ 1 + a^2 := by
  rcases hm with rfl | rfl
  · simp only [pow_one, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [sq_nonneg (|a|-1), sq_abs a]
  · simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    linarith

theorem measurable_phaseAverage {p : Problem} {f : State p → ℂ}
    (hf : Measurable f) (m : ℕ) (t : ℝ) : Measurable (phaseAverage p m t f) := by
  letI := MGX047.probability_coordinateWiener p.N
  have hm := (((MGX047.measurable_freePhase p t).complex_ofReal.pow_const m).mul
    (hf.comp (MGX047.measurable_endpoint p t)))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem phaseIntegrand_integrable {p : Problem} {f : State p → ℂ}
    (hf : Test p f) {m : ℕ} (hm : m = 1 ∨ m = 2) {t : ℝ} (ht : 0 < t) (X : State p) :
    Integrable (fun w => (freePhase p t X w : ℂ)^m *
      f (Paths.projectConfiguration p.N p.M (liftedFreePath p t X w Paths.oneTime)))
      (coordinateWiener p.N) := by
  letI := MGX047.probability_coordinateWiener p.N
  let fc : C(State p, ℂ) := ⟨f, MGX048.test_continuous hf⟩
  have hmeas : Measurable (fun w => (freePhase p t X w : ℂ)^m *
      f (Paths.projectConfiguration p.N p.M (liftedFreePath p t X w Paths.oneTime))) :=
    ((((MGX047.measurable_freePhase p t).complex_ofReal.pow_const m).mul
    ((MGX048.test_continuous hf).measurable.comp (MGX047.measurable_endpoint p t))).comp
      ((measurable_const (a := X)).prodMk measurable_id))
  have hi := MGX047.integrable_freePhase_sq MGX019.N7FreeMomentStatement_holds p t X ht
  apply (((integrable_const (1 : ℝ)).add hi).mul_const ‖fc‖).mono' hmeas.aestronglyMeasurable
  exact Eventually.of_forall fun w => by
    simpa only [Pi.add_apply, norm_mul, fc, ContinuousMap.coe_mk] using
      mul_le_mul (phase_power_bound (freePhase p t X w) hm)
        (ContinuousMap.norm_coe_le_norm fc _) (norm_nonneg _) (by positivity)

theorem norm_phaseAverage_le {p : Problem} {f : State p → ℂ} {m : ℕ}
    (hm : m = 1 ∨ m = 2) {B : ℝ} (hB : 0 ≤ B) (hfb : ∀ X, ‖f X‖ ≤ B)
    {t : ℝ} (ht : 0 < t) (X : State p) :
    ‖phaseAverage p m t f X‖ ≤ (1 + MGX047.phaseMomentBound p t) * B := by
  letI := MGX047.probability_coordinateWiener p.N
  have hi := MGX047.integrable_freePhase_sq MGX019.N7FreeMomentStatement_holds p t X ht
  calc
    _ ≤ ∫ w, (1 + (freePhase p t X w)^2)*B ∂coordinateWiener p.N := by
      apply norm_integral_le_of_norm_le (((integrable_const (1 : ℝ)).add hi).mul_const B)
      exact Eventually.of_forall fun w => by
        rw [norm_mul]
        exact mul_le_mul (phase_power_bound _ hm) (hfb (Paths.projectConfiguration p.N p.M (liftedFreePath p t X w Paths.oneTime)))
          (norm_nonneg _) (by positivity : (0 : ℝ) ≤ 1 + (freePhase p t X w)^2)
    _ = (1 + ∫ w, (freePhase p t X w)^2 ∂coordinateWiener p.N)*B := by
      rw [integral_mul_const, integral_add (integrable_const (1 : ℝ)) hi]
      simp
    _ ≤ _ := by
      gcongr
      exact MGX047.integral_freePhase_sq_le_uniform MGX019.N7FreeMomentStatement_holds p t ht X

theorem phaseAverage_memLp {p : Problem} {f : State p → ℂ}
    (hf : Test p f) {m : ℕ} (hm : m = 1 ∨ m = 2) {t : ℝ} (ht : 0 < t) :
    MemLp (phaseAverage p m t f) 2 (Operators.torusLaw p.N p.M) := by
  letI := MGX047.finite_torusLaw p
  let fc : C(State p, ℂ) := ⟨f, MGX048.test_continuous hf⟩
  apply MemLp.of_bound (measurable_phaseAverage (MGX048.test_continuous hf).measurable m t
    ).aestronglyMeasurable ((1 + MGX047.phaseMomentBound p t)*‖fc‖)
  exact Eventually.of_forall fun X => norm_phaseAverage_le hm (norm_nonneg fc)
    (ContinuousMap.norm_coe_le_norm fc) ht X

def magneticDrift (p : Problem) (f : State p → ℂ) (X : State p) : ℂ :=
  2 * ∑ d : Paths.Direction p.N,
    (coefficient p X d : ℂ) * Operators.torusDerivative p.N p.M f d X

def magneticSquare (p : Problem) (f : State p → ℂ) (X : State p) : ℂ :=
  (∑ d : Paths.Direction p.N, (coefficient p X d : ℂ)^2) * f X

theorem magneticDrift_memLp {p : Problem} {f : State p → ℂ} (hf : Test p f) :
    MemLp (magneticDrift p f) 2 (Operators.torusLaw p.N p.M) :=
  (memLp_finsetSum Finset.univ fun d _ =>
    (MGX048.coefficient_memLp_top p d).fun_mul (MGX048.derivative_memLp hf d)).const_mul 2

theorem magneticSquare_memLp {p : Problem} {f : State p → ℂ} (hf : Test p f) :
    MemLp (magneticSquare p f) 2 (Operators.torusLaw p.N p.M) := by
  have hC : MemLp (fun X : State p => ∑ d : Paths.Direction p.N,
      (coefficient p X d : ℂ)^2) ∞ (Operators.torusLaw p.N p.M) := by
    apply memLp_finsetSum
    intro d _
    simpa only [pow_two] using
      (MGX048.coefficient_memLp_top p d).fun_mul (MGX048.coefficient_memLp_top p d)
  exact hC.fun_mul (MGX048.test_memLp hf)

/-- The phase term of degree one, before multiplication by the imaginary unit. -/
def LinearPhaseLimitStatement : Prop :=
  ∀ p, Regular p → ∀ f, Test p f →
    Tendsto (fun t : ℝ => t⁻¹ • toL2 (Operators.torusLaw p.N p.M) (phaseAverage p 1 t f))
      (𝓝[>] 0) (𝓝 (toL2 (Operators.torusLaw p.N p.M) (magneticDrift p f)))

/-- The phase term of degree two, before the Taylor factor one half. -/
def SquarePhaseLimitStatement : Prop :=
  ∀ p, Regular p → ∀ f, Test p f →
    Tendsto (fun t : ℝ => t⁻¹ • toL2 (Operators.torusLaw p.N p.M) (phaseAverage p 2 t f))
      (𝓝[>] 0) (𝓝 ((2 : ℂ) • toL2 (Operators.torusLaw p.N p.M) (magneticSquare p f)))

end SFLean.Full.Contrib.CC01.Rot
