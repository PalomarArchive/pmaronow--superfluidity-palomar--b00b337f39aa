module

public import SFLean.Full.Contrib.ACAL.Quantum
public import SFLean.W.F2TA003.CloseMoment

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ACAL47

theorem bounded_negative_log_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Q : Ω → ℝ) (hQ : Measurable Q)
    (hbound : ∃ M : ℝ, ∀ x, |Q x| ≤ M) :
    Continuous (fun t : ℝ => -Real.log (∫ x, Real.exp (-2*t*Q x) ∂μ)) ∧
    (∀ t : ℝ, HasDerivAt (fun s : ℝ => -Real.log (∫ x, Real.exp (-2*s*Q x) ∂μ))
      (2*((∫ x, Q x*Real.exp (-2*t*Q x) ∂μ) /
        (∫ x, Real.exp (-2*t*Q x) ∂μ))) t) := by
  have hint (t : ℝ) := F2TA003.bounded_exp_integrable μ Q hQ hbound t
  have hset : ProbabilityTheory.integrableExpSet Q μ = univ :=
    Set.eq_univ_of_forall hint
  have hmem (t : ℝ) : t ∈ interior (ProbabilityTheory.integrableExpSet Q μ) := by
    rw [hset, interior_univ]
    trivial
  have hdiff : Differentiable ℝ (ProbabilityTheory.cgf Q μ) :=
    fun t => (ProbabilityTheory.analyticAt_cgf (hmem t)).differentiableAt
  constructor
  · change Continuous (fun t : ℝ => -(ProbabilityTheory.cgf Q μ (-2*t)))
    exact (hdiff.continuous.comp ((continuous_const : Continuous (fun _ : ℝ => (-2 : ℝ))).mul
      continuous_id)).neg
  · intro t
    have hd := ((hdiff (-2*t)).hasDerivAt.comp t
      ((hasDerivAt_id t).const_mul (-2))).neg
    rw [ProbabilityTheory.deriv_cgf (hmem (-2*t))] at hd
    convert hd using 1
    · rfl
    · dsimp [ProbabilityTheory.mgf]
      ring

theorem normalized_tilt_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Q : Ω → ℝ) (hQ : Measurable Q) (t Z : ℝ) (hZ : 0 < Z)
    (hi : Integrable (fun x => Q x*Real.exp (t*Q x)) μ) :
    Integrable Q (μ.withDensity (fun x => ENNReal.ofReal (Real.exp (t*Q x)/Z))) ∧
    (∫ x, Q x ∂μ.withDensity (fun x => ENNReal.ofReal (Real.exp (t*Q x)/Z))) =
      (∫ x, Q x*Real.exp (t*Q x) ∂μ)/Z := by
  have hw : Measurable (fun x => ENNReal.ofReal (Real.exp (t*Q x)/Z)) :=
    ENNReal.measurable_ofReal.comp ((hQ.const_mul t).exp.div_const Z)
  have heq : (fun x => Real.exp (t*Q x)/Z*Q x) =
      (fun x => (Q x*Real.exp (t*Q x))/Z) := by
    funext x
    ring
  constructor
  · rw [integrable_withDensity_iff_integrable_smul' hw
      (ae_of_all μ (fun _ => ENNReal.ofReal_lt_top))]
    simp_rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ.le), smul_eq_mul]
    rw [heq]
    exact hi.div_const Z
  · rw [integral_withDensity_eq_integral_toReal_smul hw
      (ae_of_all μ (fun _ => ENNReal.ofReal_lt_top))]
    simp_rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ.le), smul_eq_mul]
    rw [heq, integral_div]

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem multiplierValid_const_mul {g : Geometry} {j : ℕ} {Q : Config j → ℝ}
    (hQ : multiplierValid g j Q) (c : ℝ) :
    multiplierValid g j (fun X => c*Q X) := by
  obtain ⟨hper, hsym, ⟨L, hL⟩, M, hM⟩ := hQ
  refine ⟨?_, ?_, ⟨_, (lipschitzWith_smul c).comp hL⟩, |c| * M, ?_⟩
  · cases g with
    | container U => trivial
    | torus K =>
      intro z X
      have h := hper z X
      simp only [Complex.ofReal_mul]
      exact congrArg (fun w : ℂ => (c : ℂ)*w) h
  · intro π X
    exact congrArg (fun w : ℝ => c*w) (hsym π X)
  · intro X
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hM X) (abs_nonneg c)

theorem gradientSq_const_mul {j : ℕ} (Q : Config j → ℝ) (c : ℝ) (X : Config j) :
    gradientSq (fun Y => c*Q Y) X = c^2*gradientSq Q X := by
  have hf : fderiv ℝ (fun Y => c*Q Y) X = c • fderiv ℝ Q X := by
    exact congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := Q) c) X
  simp only [gradientSq, hf, smul_apply, smul_eq_mul, norm_mul,
    mul_pow, Real.norm_eq_abs, sq_abs, Finset.mul_sum]

end SFLean.Full.W.ACAL47
