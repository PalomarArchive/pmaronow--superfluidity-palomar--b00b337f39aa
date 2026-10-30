module

public import SFLean.Full.Contrib.CC01.Rot.SquareReduction

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.CC01.Rot
open SFLean.Full.Defs SFLean.Full.Magnetic SFLean.Full.W

theorem squarePhaseLimit_of_covariance (hcov : EndpointPhaseCovarianceStatement) :
    SquarePhaseLimitStatement := by
  intro p _hp f hf
  letI := MGX047.finite_torusLaw p
  let fc : C(State p, ℂ) := ⟨f, MGX048.test_continuous hf⟩
  let B := MGX047.phaseMomentConstant p * ‖fc‖
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht ht1
    exact ⟨ht, ht1.le⟩
  have hpoint (X : State p) : Tendsto (fun t : ℝ => t⁻¹ • phaseAverage p 2 t f X)
      (𝓝[>] 0) (𝓝 ((2 : ℂ)*magneticSquare p f X)) := by
    have h := squarePhase_pointwise hf X
    rw [hcov p X] at h
    simpa only [magneticSquare, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_sum, Complex.ofReal_pow, mul_assoc] using h
  have hb (X : State p) : ‖(2 : ℂ)*magneticSquare p f X‖ ≤ B := by
    apply le_of_tendsto (hpoint X).norm
    filter_upwards [hsmall] with t ht
    exact norm_scaled_squarePhase_le (norm_nonneg fc) (ContinuousMap.norm_coe_le_norm fc)
      ht.1 ht.2 X
  let F := fun (t : ℝ) (X : State p) =>
    t⁻¹ • phaseAverage p 2 t f X - (2 : ℂ)*magneticSquare p f X
  have hm : ∀ᶠ t : ℝ in 𝓝[>] 0, MemLp (F t) 2 (Operators.torusLaw p.N p.M) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ((phaseAverage_memLp hf (Or.inr rfl : 2 = 1 ∨ 2 = 2) ht).const_smul t⁻¹).sub
      ((magneticSquare_memLp hf).const_mul 2)
  have hbd : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᵐ X ∂Operators.torusLaw p.N p.M,
      ‖F t X‖ ≤ 2*B := by
    filter_upwards [hsmall] with t ht
    exact Eventually.of_forall fun X => by
      apply (norm_sub_le _ _).trans
      have h1 := norm_scaled_squarePhase_le (norm_nonneg fc)
        (ContinuousMap.norm_coe_le_norm fc) ht.1 ht.2 X
      have h2 := hb X
      change ‖t⁻¹ • phaseAverage p 2 t f X‖ ≤ B at h1
      linarith
  have hz := MGX047.tendsto_toL2_zero_of_bound (Operators.torusLaw p.N p.M) F hm (2*B) hbd
    (Eventually.of_forall fun X => by simpa [F] using (hpoint X).sub_const ((2 : ℂ)*magneticSquare p f X))
  rw [← tendsto_sub_nhds_zero_iff]
  apply hz.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change toL2 (Operators.torusLaw p.N p.M)
    (t⁻¹ • phaseAverage p 2 t f - (2 : ℂ) • magneticSquare p f) = _
  rw [MGX048.toL2_sub
    ((phaseAverage_memLp hf (Or.inr rfl : 2 = 1 ∨ 2 = 2) ht).const_smul t⁻¹)
    ((magneticSquare_memLp hf).const_smul (2 : ℂ)),
    MGX048.toL2_real_smul (phaseAverage_memLp hf (Or.inr rfl : 2 = 1 ∨ 2 = 2) ht),
    toL2_complex_smul (magneticSquare_memLp hf)]

theorem gaussianTaylorLimit_of_linear_and_covariance
    (hlinear : LinearPhaseLimitStatement) (hcov : EndpointPhaseCovarianceStatement) :
    GaussianTaylorLimitStatement :=
  gaussianTaylorLimit_of_phase_limits hlinear (squarePhaseLimit_of_covariance hcov)

end SFLean.Full.Contrib.CC01.Rot
