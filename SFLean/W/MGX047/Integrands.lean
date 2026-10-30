module

public import SFLean.W.MGX047.Polynomial
public import SFLean.W.MGX047.Potential
public import SFLean.W.MGX047.Remainder
public import SFLean.W.MGX047.Scaling

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX047
open SFLean.Full.Defs SFLean.Full.Magnetic

def remainderIntegrand (p : Problem) (t : ℝ) (f : State p → ℂ) (X : State p)
    (w : Paths.Direction p.N → C(Paths.Time, ℝ)) : ℂ :=
  t⁻¹ • (fullRemainder (freePhase p t X w) (freePotential p t X w) (t*p.potential X) *
    f (Paths.projectConfiguration p.N p.M (liftedFreePath p t X w Paths.oneTime)))

theorem measurable_remainderIntegrand {p : Problem} {f : State p → ℂ}
    (hp : Measurable p.potential) (hf : Measurable f) (t : ℝ) :
    Measurable (fun z : State p × (Paths.Direction p.N → C(Paths.Time, ℝ)) =>
      remainderIntegrand p t f z.1 z.2) := by
  have hφ := (measurable_freePhase p t).complex_ofReal
  have hV := (measurable_freePotential p hp t).complex_ofReal
  have hq : Measurable (fun z : State p × (Paths.Direction p.N → C(Paths.Time, ℝ)) =>
      ((t*p.potential z.1 : ℝ) : ℂ)) := ((hp.comp measurable_fst).const_mul t).complex_ofReal
  have hpoly := (((measurable_const (a := (1 : ℂ))).sub (hφ.const_mul Complex.I)).sub
    ((hφ.pow_const 2).div_const 2)).sub hq
  exact (((((hφ.const_mul (-Complex.I)).sub hV).cexp).sub hpoly).mul
    (hf.comp (measurable_endpoint p t))).const_smul t⁻¹

theorem integrable_freeIntegrand {p : Problem} (hp : Regular p) {f : State p → ℂ}
    (hf : Test p f) (t : ℝ) (X : State p) :
    Integrable (fun w => Complex.exp (-Complex.I * (freePhase p t X w : ℂ) -
      (freePotential p t X w : ℂ)) *
      f (Paths.projectConfiguration p.N p.M (liftedFreePath p t X w Paths.oneTime)))
      (coordinateWiener p.N) := by
  letI : Fact (0 < p.M.val) := ⟨p.M.property⟩
  letI := probability_coordinateWiener p.N
  let fc : C(State p, ℂ) := ⟨f, continuous_test hf⟩
  have hφ := ((measurable_freePhase p t).comp
    ((measurable_const (a := X)).prodMk measurable_id)).complex_ofReal
  have hV := ((measurable_freePotential p hp.1.2.2.2.1 t).comp
    ((measurable_const (a := X)).prodMk measurable_id)).complex_ofReal
  have he := (((hφ.const_mul (-Complex.I)).sub hV).cexp).mul
    ((continuous_test hf).measurable.comp ((measurable_endpoint p t).comp
      ((measurable_const (a := X)).prodMk measurable_id)))
  refine Integrable.of_bound he.aestronglyMeasurable (Real.exp (|t| * p.bound)*‖fc‖) ?_
  filter_upwards [] with w
  rw [norm_mul]
  exact mul_le_mul (norm_freeMultiplier_le hp.1 t X w) (ContinuousMap.norm_coe_le_norm fc _)
    (norm_nonneg _) (Real.exp_nonneg _)

theorem integrable_quadraticIntegrand (h7 : N7FreeMomentStatement) {p : Problem}
    (hp : Regular p) {f : State p → ℂ} (hf : Test p f) (t : ℝ) (ht : 0 < t) (X : State p) :
    Integrable (fun w => (1 - Complex.I * (freePhase p t X w : ℂ) -
        (freePhase p t X w : ℂ)^2/2 - (t*p.potential X : ℝ)) *
      f (Paths.projectConfiguration p.N p.M (liftedFreePath p t X w Paths.oneTime)))
      (coordinateWiener p.N) := by
  letI : Fact (0 < p.M.val) := ⟨p.M.property⟩
  letI := probability_coordinateWiener p.N
  let fc : C(State p, ℂ) := ⟨f, continuous_test hf⟩
  have hm := (measurable_quadraticIntegrand hp.1.2.2.2.1 (continuous_test hf).measurable t).comp
    ((measurable_const (a := X)).prodMk measurable_id)
  have hi := integrable_freePhase_sq h7 p t X ht
  refine ((((integrable_const (2 : ℝ)).add (hi.const_mul 2)).add
    (integrable_const (|t| * p.bound))).mul_const ‖fc‖).mono' hm.aestronglyMeasurable ?_
  filter_upwards [] with w
  simp only [Pi.add_apply]
  rw [norm_mul]
  apply mul_le_mul _ (ContinuousMap.norm_coe_le_norm fc _) (norm_nonneg _) _
  · exact (norm_quadraticPolynomial_le _ _).trans (by
      rw [abs_mul]
      gcongr
      exact hp.1.2.2.2.2.2.1 X)
  · have hb : 0 ≤ p.bound := hp.1.2.2.2.2.1
    positivity

theorem integral_remainderIntegrand (h7 : N7FreeMomentStatement) {p : Problem}
    (hp : Regular p) {f : State p → ℂ} (hf : Test p f) (t : ℝ) (ht : 0 < t) (X : State p) :
    (∫ w, remainderIntegrand p t f X w ∂coordinateWiener p.N) =
      t⁻¹ • (freeAverage p t f X - quadraticAverage p t f X) := by
  unfold remainderIntegrand
  rw [integral_smul]
  congr 1
  calc
    _ = ∫ w, Complex.exp (-Complex.I * (freePhase p t X w : ℂ) -
        (freePotential p t X w : ℂ)) *
        f (Paths.projectConfiguration p.N p.M (liftedFreePath p t X w Paths.oneTime)) -
        (1 - Complex.I * (freePhase p t X w : ℂ) -
          (freePhase p t X w : ℂ)^2/2 - (t*p.potential X : ℝ)) *
        f (Paths.projectConfiguration p.N p.M (liftedFreePath p t X w Paths.oneTime))
        ∂coordinateWiener p.N := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun w => sub_mul _ _ _
    _ = _ := integral_sub (integrable_freeIntegrand hp hf t X)
      (integrable_quadraticIntegrand h7 hp hf t ht X)

theorem remainderIntegrand_tendsto (h3 : N3ConvergenceStatement) {p : Problem}
    (hp : Regular p) {f : State p → ℂ} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ X, ‖f X‖ ≤ B)
    (X : State p) :
    ∀ᵐ w ∂coordinateWiener p.N, Tendsto (fun t : ℝ => remainderIntegrand p t f X w)
      (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [freePhase_scaling h3 p] with w hw
  have h := tendsto_scaledFullRemainder (centralPhase p w)
    (freePhase p (1/2) X w-centralPhase p w) (p.potential X) p.bound hp.1.2.2.2.2.1
    (fun t => meanPotential p t X w) (fun t => abs_meanPotential_le hp.1 t X w)
    ((tendsto_meanPotential hp X w).mono_left nhdsWithin_le_nhds)
  have he : (fun t : ℝ => t⁻¹ • fullRemainder (freePhase p t X w)
      (freePotential p t X w) (t*p.potential X)) =ᶠ[𝓝[>] 0]
      (fun t => t⁻¹ • fullRemainder
        (scaledPhase (centralPhase p w) (freePhase p (1/2) X w-centralPhase p w) t)
        (t*meanPotential p t X w) (t*p.potential X)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hw t ht X]
    rfl
  have h0 := (tendsto_congr' he).mpr h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa using h0.norm.mul_const B)
  exact Filter.Eventually.of_forall fun t => by
    unfold remainderIntegrand
    rw [norm_smul, norm_mul, Real.norm_eq_abs, abs_inv]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (hf (Paths.projectConfiguration p.N p.M (liftedFreePath p t X w Paths.oneTime)))
      (mul_nonneg (inv_nonneg.mpr (abs_nonneg t)) (norm_nonneg _))

end SFLean.Full.W.MGX047
