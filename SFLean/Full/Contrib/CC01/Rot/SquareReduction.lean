module

public import SFLean.Full.Contrib.CC01.Rot.GaussianAssembly

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.CC01.Rot
open SFLean.Full.Defs SFLean.Full.Magnetic SFLean.Full.W

attribute [local irreducible] freePhase liftedFreePath coordinateWiener

def endpointPhase (p : Problem) (X : State p)
    (w : Paths.Direction p.N → C(Paths.Time, ℝ)) : ℝ :=
  freePhase p (1/2) X w - MGX047.centralPhase p w

/-- A finite Gaussian covariance identity, with no limit or semigroup in its statement. -/
def EndpointPhaseCovarianceStatement : Prop :=
  ∀ (p : Problem) (X : State p),
    (∫ w, (endpointPhase p X w)^2 ∂coordinateWiener p.N) =
      ∑ d : Paths.Direction p.N, coefficient p X d ^ 2

theorem endpointPhase_memLp (p : Problem) (X : State p) :
    MemLp (endpointPhase p X) 2 (coordinateWiener p.N) :=
  (MGX047.memLp_freePhase MGX019.N7FreeMomentStatement_holds p (1/2) X (by norm_num)).sub
    (MGX047.memLp_centralPhase MGX019.N7FreeMomentStatement_holds p)

theorem scaled_phase_square (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    t⁻¹ * ((2*t)*a + Real.sqrt (2*t)*b)^2 =
      4*t*a^2 + 4*Real.sqrt (2*t)*a*b + 2*b^2 := by
  calc
    _ = 4*t*a^2 + 4*Real.sqrt (2*t)*a*b + (t⁻¹*(Real.sqrt (2*t))^2)*b^2 := by
      field_simp
      <;> ring
    _ = _ := by
      rw [Real.sq_sqrt (by positivity : 0 ≤ 2*t)]
      field_simp
      <;> ring

theorem tendsto_scaled_phase_square (a b : ℝ) :
    Tendsto (fun t : ℝ => t⁻¹*((2*t)*a + Real.sqrt (2*t)*b)^2)
      (𝓝[>] 0) (𝓝 (2*b^2)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp (ht.const_mul 2)
  have h := (((ht.const_mul 4).mul_const (a^2)).add
    (((hs.const_mul 4).mul_const a).mul_const b)).add_const (2*b^2)
  simp only [mul_zero, zero_mul, Real.sqrt_zero, zero_add] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (scaled_phase_square a b ht).symm

theorem squarePhase_pointwise {p : Problem} {f : State p → ℂ} (hf : Test p f) (X : State p) :
    Tendsto (fun t : ℝ => t⁻¹ • phaseAverage p 2 t f X) (𝓝[>] 0)
      (𝓝 ((2 * ∫ w, (endpointPhase p X w)^2 ∂coordinateWiener p.N : ℝ) * f X)) := by
  letI := MGX047.probability_coordinateWiener p.N
  let fc : C(State p, ℂ) := ⟨f, MGX048.test_continuous hf⟩
  let D := fun w => 8*(MGX047.centralPhase p w)^2 + 4*(endpointPhase p X w)^2
  have hD : Integrable D (coordinateWiener p.N) :=
    ((MGX047.memLp_centralPhase MGX019.N7FreeMomentStatement_holds p).integrable_sq.const_mul 8).add
      ((endpointPhase_memLp p X).integrable_sq.const_mul 4)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht ht1
    exact ⟨ht, ht1.le⟩
  have hmeas (t : ℝ) : AEStronglyMeasurable (fun w =>
      t⁻¹ • ((freePhase p t X w : ℂ)^2 *
        f (Paths.projectConfiguration p.N p.M (liftedFreePath p t X w Paths.oneTime))))
      (coordinateWiener p.N) := by
    have hm : Measurable (fun w => (freePhase p t X w : ℂ)^2 *
        f (Paths.projectConfiguration p.N p.M (liftedFreePath p t X w Paths.oneTime))) :=
      ((((MGX047.measurable_freePhase p t).complex_ofReal.pow_const 2).mul
        ((MGX048.test_continuous hf).measurable.comp (MGX047.measurable_endpoint p t))).comp
        ((measurable_const (a := X)).prodMk measurable_id))
    exact hm.aestronglyMeasurable.const_smul t⁻¹
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := coordinateWiener p.N) (l := 𝓝[>] (0 : ℝ))
    (f := fun w => ((2*(endpointPhase p X w)^2 : ℝ) : ℂ)*f X)
    (fun w => D w * ‖fc‖) (Eventually.of_forall hmeas) ?_
    (hD.mul_const ‖fc‖) ?_
  · have hi := (endpointPhase_memLp p X).integrable_sq
    simpa only [integral_smul, phaseAverage, integral_mul_const, integral_const_mul,
      integral_complex_ofReal, Complex.ofReal_mul] using h
  · filter_upwards [hsmall] with t ht
    filter_upwards [MGX047.freePhase_scaling MGX014.N3ConvergenceStatement_holds p] with w hw
    have hs : (freePhase p t X w)^2 ≤ D w*t := by
      rw [hw t ht.1 X]
      exact MGX047.scaledPhase_sq_le _ _ ht.1 ht.2
    have hdiv : t⁻¹*(freePhase p t X w)^2 ≤ D w := by
      apply (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr ht.1.le)).trans_eq
      field_simp [ne_of_gt ht.1]
    calc
      _ = (t⁻¹*(freePhase p t X w)^2) *
          ‖f (Paths.projectConfiguration p.N p.M (liftedFreePath p t X w Paths.oneTime))‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht.1), norm_mul,
          norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_assoc]
      _ ≤ _ := mul_le_mul hdiv (ContinuousMap.norm_coe_le_norm fc _)
        (norm_nonneg _) (by dsimp [D]; positivity)
  · filter_upwards [MGX047.freePhase_scaling MGX014.N3ConvergenceStatement_holds p] with w hw
    have hs := tendsto_scaled_phase_square (MGX047.centralPhase p w) (endpointPhase p X w)
    have hsc : Tendsto (fun t : ℝ => ((t⁻¹*(freePhase p t X w)^2 : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 ((2*(endpointPhase p X w)^2 : ℝ) : ℂ)) := by
      apply (Complex.continuous_ofReal.continuousAt.tendsto.comp hs).congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hw t ht X]
      rfl
    have he : Tendsto (fun t : ℝ => f (Paths.projectConfiguration p.N p.M
        (liftedFreePath p t X w Paths.oneTime))) (𝓝[>] 0) (𝓝 (f X)) :=
      ((MGX048.test_continuous hf).continuousAt.tendsto.comp
      (MGX047.tendsto_projected_trajectory p X w Paths.oneTime)).mono_left nhdsWithin_le_nhds
    convert hsc.mul he using 1
    funext t
    simp only [RCLike.real_smul_eq_coe_mul, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_pow]
    ring

theorem norm_squarePhaseAverage_le {p : Problem} {f : State p → ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hfb : ∀ X, ‖f X‖ ≤ B) {t : ℝ} (ht : 0 < t) (X : State p) :
    ‖phaseAverage p 2 t f X‖ ≤ MGX047.phaseMomentBound p t * B := by
  have hi := MGX047.integrable_freePhase_sq MGX019.N7FreeMomentStatement_holds p t X ht
  calc
    _ ≤ ∫ w, (freePhase p t X w)^2 * B ∂coordinateWiener p.N := by
      apply norm_integral_le_of_norm_le (hi.mul_const B)
      exact Eventually.of_forall fun w => by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        exact mul_le_mul_of_nonneg_left (hfb _) (sq_nonneg _)
    _ = (∫ w, (freePhase p t X w)^2 ∂coordinateWiener p.N)*B := integral_mul_const _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (MGX047.integral_freePhase_sq_le_uniform MGX019.N7FreeMomentStatement_holds p t ht X) hB

theorem norm_scaled_squarePhase_le {p : Problem} {f : State p → ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hfb : ∀ X, ‖f X‖ ≤ B) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (X : State p) :
    ‖t⁻¹ • phaseAverage p 2 t f X‖ ≤ MGX047.phaseMomentConstant p * B := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
  calc
    _ ≤ t⁻¹ * (MGX047.phaseMomentBound p t * B) :=
      mul_le_mul_of_nonneg_left (norm_squarePhaseAverage_le hB hfb ht X) (inv_nonneg.mpr ht.le)
    _ ≤ t⁻¹ * ((t*MGX047.phaseMomentConstant p)*B) := by
      gcongr
      exact MGX047.phaseMomentBound_le p ht ht1
    _ = _ := by field_simp

end SFLean.Full.Contrib.CC01.Rot
