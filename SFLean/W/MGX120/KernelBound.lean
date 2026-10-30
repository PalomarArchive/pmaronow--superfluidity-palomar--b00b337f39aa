module

public import SFLean.Full.Magnetic.SpectralNodes

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX120
open SFLean.Full.Defs SFLean.Full.Magnetic

theorem timeLaw_finite : IsFiniteMeasure timeLaw := by
  let : IsFiniteMeasure (Operators.realLebesgue.restrict (Icc (0 : ℝ) 1)) := by
    apply isFiniteMeasure_restrict.mpr
    let : IsLocallyFiniteMeasure Operators.realLebesgue := by
      unfold Operators.realLebesgue
      infer_instance
    exact isCompact_Icc.measure_lt_top.ne
  unfold timeLaw
  infer_instance

theorem torusLaw_finite (N : ℕ) (L : Length) :
    IsFiniteMeasure (Operators.torusLaw N L) := by
  let : IsLocallyFiniteMeasure Operators.realLebesgue := by
    unfold Operators.realLebesgue
    infer_instance
  let : IsFiniteMeasure (Operators.realLebesgue.restrict (Ico 0 L.val)) := by
    apply isFiniteMeasure_restrict.mpr
    exact ne_top_of_le_ne_top isCompact_Icc.measure_lt_top.ne
      (measure_mono Ico_subset_Icc_self)
  let : IsFiniteMeasure (Operators.circleLaw L) := by
    unfold Operators.circleLaw
    infer_instance
  unfold Operators.torusLaw
  infer_instance

theorem bridgeMultiplier_bound (p : Problem) (hp : Valid p) (β : Duration)
    (x : Paths.ContainerPath p.N) :
    ‖bridgeMultiplier p β x‖ ≤
      Real.exp (β.val * (p.bound * timeLaw.real univ)) := by
  classical
  let := timeLaw_finite
  have hi : ‖∫ s, p.potential (Paths.projectConfiguration p.N p.M (x s)) ∂timeLaw‖ ≤
      p.bound * timeLaw.real univ := by
    apply norm_integral_le_of_norm_le_const
    exact ae_of_all _ fun s => by
      simpa only [Real.norm_eq_abs] using hp.2.2.2.2.2.1 _
  unfold bridgeMultiplier Set.indicator
  split_ifs with hx
  · rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.sub_re, Complex.neg_re, Complex.I_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero,
      Complex.mul_re, neg_zero]
    have hlow := (neg_le_abs
      (∫ s, p.potential (Paths.projectConfiguration p.N p.M (x s)) ∂timeLaw)).trans hi
    nlinarith [β.property]
  · simp only [norm_zero]
    exact (Real.exp_pos _).le

theorem bridge_mass_bound (N : ℕ) (β : Duration) (X Y : Paths.Start N) :
    Paths.euclideanBridge N β X Y univ ≤
      ENNReal.ofReal ((Real.rpow (4 * Real.pi * β.val) (-3 / 2 : ℝ)) ^ N) := by
  have hb : 0 < β.val := β.property
  let : IsProbabilityMeasure Paths.noiseLaw := by
    unfold Paths.noiseLaw
    infer_instance
  let : IsProbabilityMeasure (Paths.independentNoise N) := by
    unfold Paths.independentNoise
    infer_instance
  let : IsProbabilityMeasure (Paths.normalizedEuclideanBridge N β X Y) := by
    unfold Paths.normalizedEuclideanBridge
    infer_instance
  simp only [Paths.euclideanBridge, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [ENNReal.ofReal_pow
    (show 0 ≤ Real.rpow (4 * Real.pi * β.val) (-3 / 2 : ℝ) from
      Real.rpow_nonneg (by positivity) _) N]
  unfold Paths.endpointWeight
  calc
    _ ≤ ∏ _i : Fin N,
        ENNReal.ofReal (Real.rpow (4 * Real.pi * β.val) (-3 / 2 : ℝ)) := by
      apply Finset.prod_le_prod
      intro i _
      apply ENNReal.ofReal_le_ofReal
      unfold Paths.heatDensity
      apply mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _)
      apply Real.exp_le_one_iff.mpr
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    _ = _ := by simp

theorem kernel_bound (p : Problem) (hp : Valid p) (β : Duration) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X Y, ‖kernel p β X Y‖ ≤ C := by
  let B := (Real.rpow (4 * Real.pi * β.val) (-3 / 2 : ℝ)) ^ p.N
  have hB : 0 ≤ B := by
    have hb := β.property
    dsimp [B]
    positivity
  let C := Real.exp (β.val * (p.bound * timeLaw.real univ))
  refine ⟨C * B, mul_nonneg (Real.exp_pos _).le hB, ?_⟩
  intro X Y
  let μ := Paths.euclideanBridge p.N β
    (Paths.representative p.N p.M X) (Paths.representative p.N p.M Y)
  have hm : μ univ ≤ ENNReal.ofReal B := bridge_mass_bound p.N β _ _
  let : IsFiniteMeasure μ :=
    ⟨lt_of_le_of_lt hm ENNReal.ofReal_lt_top⟩
  have hreal : μ.real univ ≤ B := by
    simpa only [Measure.real, ENNReal.toReal_ofReal hB] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  calc
    ‖kernel p β X Y‖ ≤ C * μ.real univ :=
      norm_integral_le_of_norm_le_const (ae_of_all _ (bridgeMultiplier_bound p hp β))
    _ ≤ C * B := mul_le_mul_of_nonneg_left hreal (Real.exp_pos _).le

theorem symKernel_bound (p : Problem) (hp : Valid p) (β : Duration) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X Y, ‖symKernel p β X Y‖ ≤ C := by
  classical
  obtain ⟨B, hB, hb⟩ := kernel_bound p hp β
  refine ⟨‖(p.N.factorial : ℂ)⁻¹‖ * ∑ _σ : Equiv.Perm (Fin p.N), B,
    mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => hB), ?_⟩
  intro X Y
  unfold symKernel
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => hb X _)

theorem symKernel_square_integral_ne_top (p : Problem) (hp : Valid p) (β : Duration) :
    (∫⁻ X in p.domain, ∫⁻ Y in p.domain, ENNReal.ofReal (‖symKernel p β X Y‖ ^ 2)
      ∂Operators.torusLaw p.N p.M ∂Operators.torusLaw p.N p.M) ≠ ⊤ := by
  obtain ⟨C, _, hC⟩ := symKernel_bound p hp β
  let := torusLaw_finite p.N p.M
  apply ne_top_of_le_ne_top (b :=
    ∫⁻ _X in p.domain, ∫⁻ _Y in p.domain, ENNReal.ofReal (C ^ 2)
      ∂Operators.torusLaw p.N p.M ∂Operators.torusLaw p.N p.M)
  · simp only [lintegral_const]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _)) (measure_ne_top _ _)
  · apply lintegral_mono
    intro X
    apply lintegral_mono
    intro Y
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hC X Y) 2)

end SFLean.Full.W.MGX120
