module

public import SFLean.W.HFKA.BridgeWeights

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.UFK13S

open SFLean.Full.Contrib.BHYP SFLean.Full.W.HFKA

theorem exp_difference_le {a z : ℝ} (hz : |z| ≤ a) :
    |Real.exp z - 1| ≤ Real.exp a - 1 := by
  apply abs_le.mpr
  constructor
  · have h₁ := Real.add_one_le_exp z
    have h₂ := Real.add_one_le_exp a
    linarith [(abs_le.mp hz).1]
  · have h := Real.exp_le_exp.mpr (abs_le.mp hz).2
    linarith

theorem pathWeight_difference_le {X : Type} (G : Set X) (V : X → ℝ)
    (M : ℝ) (hbound : ∀ x, |V x| ≤ M) (t : Defs.Paths.Duration)
    (p : Defs.Paths.Time → X)
    (hi : Integrable (fun s => V (p s)) Fix2.OP.timeLaw) :
    |pathWeight G V t p - pathWeight G (fun _ => 0) t p| ≤
      (Real.exp (M * t.val) - 1) * pathWeight G (fun _ => 0) t p := by
  have hz : |-t.val * ∫ s, V (p s) ∂Fix2.OP.timeLaw| ≤ M * t.val := by
    rw [abs_mul, abs_neg, abs_of_pos t.property]
    nlinarith [timePotential_abs_le V M hbound p hi, t.property]
  by_cases hs : ∀ s, p s ∈ G
  · simpa only [pathWeight, ite_eq_left hs, integral_zero, mul_zero,
      Real.exp_zero, mul_one] using exp_difference_le hz
  · simp only [pathWeight, ite_eq_right hs, sub_self, abs_zero, mul_zero, le_refl]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem euclideanKernel_zero_nonneg (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Euclidean ι)) (t : Defs.Paths.Duration) (x y : Euclidean ι) :
    0 ≤ (euclideanKernel ι κ G (fun _ => 0) t x y).re := by
  change 0 ≤ gaussianDensity ι κ t x y *
    ∫ noise, pathWeight G (fun _ => 0) t (bridgePoint ι κ t x y noise) ∂bridgeNoiseLaw ι
  exact mul_nonneg (gaussianDensity_nonneg ι κ hκ t x y)
    (integral_nonneg fun _ => pathWeight_nonneg _ _ _ _)

theorem euclideanKernel_difference_le (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Euclidean ι)) (hG : IsOpen G) (V : Euclidean ι → ℝ)
    (hV : Measurable V) (M : ℝ) (hbound : ∀ x, |V x| ≤ M)
    (t : Defs.Paths.Duration) (x y : Euclidean ι) :
    ‖euclideanKernel ι κ G V t x y - euclideanKernel ι κ G (fun _ => 0) t x y‖ ≤
      (Real.exp (M * t.val) - 1) * (euclideanKernel ι κ G (fun _ => 0) t x y).re := by
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := by
    unfold bridgeNoiseLaw Defs.Paths.noiseLaw
    infer_instance
  let p := euclideanBridgePath ι κ t x y
  let W := fun noise => pathWeight G V t (p noise)
  let W₀ := fun noise => pathWeight G (fun _ => 0) t (p noise)
  have hi : Integrable W (bridgeNoiseLaw ι) :=
    bridgeWeight_integrable _ G hG V hV M hbound t p
      (measurable_euclideanBridgePath ι κ t x y)
  have hi₀ : Integrable W₀ (bridgeNoiseLaw ι) :=
    bridgeWeight_integrable _ G hG (fun _ => 0) measurable_const 0 (by simp) t p
      (measurable_euclideanBridgePath ι κ t x y)
  have hd : |(∫ noise, W noise ∂bridgeNoiseLaw ι) - ∫ noise, W₀ noise ∂bridgeNoiseLaw ι| ≤
      (Real.exp (M * t.val) - 1) * ∫ noise, W₀ noise ∂bridgeNoiseLaw ι := by
    rw [← integral_sub hi hi₀]
    calc
      _ ≤ ∫ noise, |W noise - W₀ noise| ∂bridgeNoiseLaw ι := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun noise => W noise - W₀ noise) (μ := bridgeNoiseLaw ι)
      _ ≤ ∫ noise, (Real.exp (M * t.val) - 1) * W₀ noise ∂bridgeNoiseLaw ι := by
        apply integral_mono_ae (hi.sub hi₀).norm (hi₀.const_mul _)
        exact Eventually.of_forall fun noise => pathWeight_difference_le G V M hbound t
          (p noise) (timePotential_integrable V hV M hbound (p noise)
            (p noise).continuous.measurable)
      _ = _ := integral_const_mul _ _
  change ‖((gaussianDensity ι κ t x y * ∫ noise, W noise ∂bridgeNoiseLaw ι : ℝ) : ℂ) -
      ((gaussianDensity ι κ t x y * ∫ noise, W₀ noise ∂bridgeNoiseLaw ι : ℝ) : ℂ)‖ ≤
    (Real.exp (M * t.val) - 1) *
      (gaussianDensity ι κ t x y * ∫ noise, W₀ noise ∂bridgeNoiseLaw ι)
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul,
    abs_of_nonneg (gaussianDensity_nonneg ι κ hκ t x y)]
  calc
    _ ≤ gaussianDensity ι κ t x y *
        ((Real.exp (M * t.val) - 1) * ∫ noise, W₀ noise ∂bridgeNoiseLaw ι) :=
      mul_le_mul_of_nonneg_left hd (gaussianDensity_nonneg ι κ hκ t x y)
    _ = _ := by ring

end SFLean.Full.W.UFK13S
