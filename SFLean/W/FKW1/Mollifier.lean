module

public import SFLean.W.FKW1.ConvolutionBounds
public import SFLean.W.FKW1.WholeSpaceCutoff

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology ContDiff

namespace SFLean.Full.W.FKW1

open SFLean.Full.W.CC01.CFK

/-- The convolution of a symmetric L2 vector and a symmetric kernel is pointwise symmetric. -/
theorem kernelConvolution_symmetric {N : ℕ} {φ : Ambient N → ℝ}
    (hφ : ∀ (σ : Equiv.Perm (Fin N)) X, φ (ambientPermute σ X) = φ X)
    (g : ContainerL2 N)
    (hg : ∀ σ : Equiv.Perm (Fin N),
      (fun X => g (ambientPermute σ X)) =ᵐ[ambientLaw N] g)
    (σ : Equiv.Perm (Fin N)) (X : Ambient N) :
    kernelConvolution N φ g (ambientPermute σ X) = kernelConvolution N φ g X := by
  let : Measure.IsAddHaarMeasure (ambientLaw N) := by unfold ambientLaw; infer_instance
  have he := (OPW010.permutation_preserves σ).integral_comp
    (OPW010.permutation σ).toHomeomorph.measurableEmbedding
    (fun Y => φ Y • g (ambientPermute σ X - Y))
  change (∫ Y, φ Y • g (ambientPermute σ X - Y) ∂ambientLaw N) = _
  rw [← he]
  apply integral_congr_ae
  filter_upwards [((ambientLaw N).measurePreserving_sub_left X).quasiMeasurePreserving.ae
    (hg σ)] with Y hY
  rw [hφ]
  have hsub : ambientPermute σ X - ambientPermute σ Y = ambientPermute σ (X - Y) :=
    ((OPW010.permutation σ).map_sub X Y).symm
  rw [hsub, hY]

/-- Nonnegative unit-mass smooth symmetric kernels with supports shrinking to zero. -/
theorem exists_localized_kernels (N : ℕ) :
    ∃ φ : ℕ → Ambient N → ℝ,
      (∀ n, ContDiff ℝ ∞ (φ n) ∧ HasCompactSupport (φ n) ∧
        (∀ (σ : Equiv.Perm (Fin N)) X, φ n (ambientPermute σ X) = φ n X) ∧
        (∀ X, 0 ≤ φ n X) ∧ (∫ X, φ n X ∂ambientLaw N) = 1) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, tsupport (φ n) ⊆ Metric.ball 0 ε := by
  let : Measure.IsAddHaarMeasure (ambientLaw N) := by unfold ambientLaw; infer_instance
  obtain ⟨f, _, hf, hc, hi, hb, h1, _, _⟩ := exists_unit_cutoff N
  let k (n : ℕ) (X : Ambient N) : ℝ := f ((generatorTime n)⁻¹ • X)
  have hk (n : ℕ) : ContDiff ℝ ∞ (k n) := by apply hf.comp; fun_prop
  have hkc (n : ℕ) : HasCompactSupport (k n) :=
    hc.comp_smul (inv_ne_zero (generatorTime_pos n).ne')
  have hkn (n : ℕ) (X : Ambient N) : 0 ≤ k n X := (hb _).1
  have hki (n : ℕ) (σ : Equiv.Perm (Fin N)) (X : Ambient N) :
      k n (ambientPermute σ X) = k n X := by
    change f (ambientPermute σ ((generatorTime n)⁻¹ • X)) = f ((generatorTime n)⁻¹ • X)
    exact hi σ _
  let m (n : ℕ) : ℝ := ∫ X, k n X ∂ambientLaw N
  have hm (n : ℕ) : 0 < m n :=
    (hk n).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (hkc n) (hkn n)
      (x := 0) (by
        change f ((generatorTime n)⁻¹ • (0 : Ambient N)) ≠ 0
        rw [smul_zero, h1 0 (by simp)]
        norm_num)
  let φ (n : ℕ) (X : Ambient N) : ℝ := (m n)⁻¹ * k n X
  refine ⟨φ, ?_, ?_⟩
  · intro n
    refine ⟨contDiff_const.mul (hk n), (hkc n).mul_left, ?_, ?_, ?_⟩
    · intro σ X
      dsimp only [φ]
      rw [hki]
    · intro X
      exact mul_nonneg (inv_nonneg.mpr (hm n).le) (hkn n X)
    · change (∫ X, (m n)⁻¹ * k n X ∂ambientLaw N) = 1
      rw [integral_const_mul]
      exact inv_mul_cancel₀ (hm n).ne'
  · intro ε hε
    obtain ⟨R, hR, hbound⟩ := hc.isCompact.isBounded.exists_pos_norm_le
    have hr0 : Tendsto (fun n => generatorTime n * R) atTop (𝓝 0) := by
      simpa only [zero_mul] using generatorTime_tendsto.mul_const R
    have hr : ∀ᶠ n in atTop, generatorTime n * R < ε := hr0.eventually (gt_mem_nhds hε)
    filter_upwards [hr] with n hn
    intro X hX
    have hkX : X ∈ tsupport (k n) := tsupport_mul_subset_right hX
    have hfX : (generatorTime n)⁻¹ • X ∈ tsupport f := by
      have he := tsupport_comp_eq_preimage f (Homeomorph.smulOfNeZero ((generatorTime n)⁻¹)
        (inv_ne_zero (generatorTime_pos n).ne'))
      have hX' : X ∈ tsupport (f ∘ Homeomorph.smulOfNeZero ((generatorTime n)⁻¹)
          (inv_ne_zero (generatorTime_pos n).ne')) := hkX
      rw [he] at hX'
      exact hX'
    have hnorm := hbound _ hfX
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (generatorTime_pos n)] at hnorm
    have hnorm' : ‖X‖ ≤ generatorTime n * R := by
      have H := mul_le_mul_of_nonneg_left hnorm (generatorTime_pos n).le
      simpa only [← mul_assoc, mul_inv_cancel₀ (generatorTime_pos n).ne', one_mul] using H
    simpa only [Metric.mem_ball, dist_zero_right] using hnorm'.trans_lt hn

end SFLean.Full.W.FKW1
