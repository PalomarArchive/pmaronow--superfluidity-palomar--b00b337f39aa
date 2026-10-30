module

public import SFLean.W.HFKA01.ConvolutionBounds
public import SFLean.W.HFKA01.WholeSpaceCutoff

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter ProbabilityTheory
open SFLean.Full.Defs SFLean.Full.Operators
open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.HFKA01

/-- Nonnegative unit-mass smooth kernels with supports shrinking to zero. -/
theorem exists_localized_kernels (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∃ φ : ℕ → Euclidean ι → ℝ,
      (∀ n, ContDiff ℝ ∞ (φ n) ∧ HasCompactSupport (φ n) ∧
        (∀ X, 0 ≤ φ n X) ∧ (∫ X, φ n X ∂euclideanLaw ι) = 1) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, tsupport (φ n) ⊆ Metric.ball 0 ε := by
  let : Measure.IsAddHaarMeasure (euclideanLaw ι) := by unfold euclideanLaw; infer_instance
  obtain ⟨f, _, hf, hc, hb, h1, _, _⟩ := exists_unit_cutoff ι
  let k (n : ℕ) (X : Euclidean ι) : ℝ := f ((bufferTime n)⁻¹ • X)
  have hk (n : ℕ) : ContDiff ℝ ∞ (k n) := by apply hf.comp; fun_prop
  have hkc (n : ℕ) : HasCompactSupport (k n) :=
    hc.comp_smul (inv_ne_zero (bufferTime_pos n).ne')
  have hkn (n : ℕ) (X : Euclidean ι) : 0 ≤ k n X := (hb _).1
  let m (n : ℕ) : ℝ := ∫ X, k n X ∂euclideanLaw ι
  have hm (n : ℕ) : 0 < m n :=
    (hk n).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (hkc n) (hkn n)
      (x := 0) (by
        change f ((bufferTime n)⁻¹ • (0 : Euclidean ι)) ≠ 0
        rw [smul_zero, h1 0 (by simp)]
        norm_num)
  let φ (n : ℕ) (X : Euclidean ι) : ℝ := (m n)⁻¹ * k n X
  refine ⟨φ, ?_, ?_⟩
  · intro n
    refine ⟨contDiff_const.mul (hk n), (hkc n).mul_left, ?_, ?_⟩
    · intro X
      exact mul_nonneg (inv_nonneg.mpr (hm n).le) (hkn n X)
    · change (∫ X, (m n)⁻¹ * k n X ∂euclideanLaw ι) = 1
      rw [integral_const_mul]
      exact inv_mul_cancel₀ (hm n).ne'
  · intro ε hε
    obtain ⟨R, hR, hbound⟩ := hc.isCompact.isBounded.exists_pos_norm_le
    have hr0 : Tendsto (fun n => bufferTime n * R) atTop (𝓝 0) := by
      simpa only [zero_mul] using bufferTime_tendsto.mul_const R
    have hr : ∀ᶠ n in atTop, bufferTime n * R < ε := hr0.eventually (gt_mem_nhds hε)
    filter_upwards [hr] with n hn
    intro X hX
    have hkX : X ∈ tsupport (k n) := tsupport_mul_subset_right hX
    have hfX : (bufferTime n)⁻¹ • X ∈ tsupport f := by
      have he := tsupport_comp_eq_preimage f (Homeomorph.smulOfNeZero ((bufferTime n)⁻¹)
        (inv_ne_zero (bufferTime_pos n).ne'))
      have hX' : X ∈ tsupport (f ∘ Homeomorph.smulOfNeZero ((bufferTime n)⁻¹)
          (inv_ne_zero (bufferTime_pos n).ne')) := hkX
      rw [he] at hX'
      exact hX'
    have hnorm := hbound _ hfX
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (bufferTime_pos n)] at hnorm
    have hnorm' : ‖X‖ ≤ bufferTime n * R := by
      have H := mul_le_mul_of_nonneg_left hnorm (bufferTime_pos n).le
      simpa only [← mul_assoc, mul_inv_cancel₀ (bufferTime_pos n).ne', one_mul] using H
    simpa only [Metric.mem_ball, dist_zero_right] using hnorm'.trans_lt hn


end SFLean.Full.W.HFKA01
