module

public import SFLean.W.HFKA03.Kernels

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK11S

open SFLean.Full.Contrib.BHYP
open SFLean.Full.W.HFKA SFLean.Full.W.HFKA03

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem fieldKernel_measurable (κ : ι → ℝ) (G : Set (Euclidean ι))
    (hG : IsOpen G) (V : Euclidean ι → ℝ) (hV : Measurable V)
    (M : ℝ) (hbound : ∀ x, |V x| ≤ M) (t : Defs.Paths.Duration) :
    Measurable (fun z : Euclidean ι × Euclidean ι => euclideanKernel ι κ G V t z.1 z.2) := by
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := by
    unfold bridgeNoiseLaw Defs.Paths.noiseLaw
    infer_instance
  have hW := (measurable_pathWeight G hG V hV M hbound t).comp
    (measurable_jointBridge κ t)
  have hI := (hW.stronglyMeasurable.integral_prod_right' (ν := bridgeNoiseLaw ι)).measurable
  exact Complex.measurable_ofReal.comp
    ((gaussianDensity_continuous κ t).measurable.mul hI)

theorem fieldKernel_norm_eq (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Euclidean ι)) (V : Euclidean ι → ℝ)
    (t : Defs.Paths.Duration) (x y : Euclidean ι) :
    ‖euclideanKernel ι κ G V t x y‖ = gaussianDensity ι κ t x y *
      ∫ noise, pathWeight G V t (bridgePoint ι κ t x y noise) ∂bridgeNoiseLaw ι := by
  unfold euclideanKernel
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact mul_nonneg (gaussianDensity_nonneg ι κ hκ t x y)
    (integral_nonneg fun noise => pathWeight_nonneg G V t _)

theorem fieldKernel_norm_le_zero (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Euclidean ι)) (hG : IsOpen G) (V : Euclidean ι → ℝ)
    (hV : Measurable V) (M : ℝ) (hbound : ∀ x, |V x| ≤ M)
    (t : Defs.Paths.Duration) (x y : Euclidean ι) :
    ‖euclideanKernel ι κ G V t x y‖ ≤
      Real.exp (M*t.val) * ‖euclideanKernel ι κ G (fun _ => 0) t x y‖ := by
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := by
    unfold bridgeNoiseLaw Defs.Paths.noiseLaw
    infer_instance
  let p := euclideanBridgePath ι κ t x y
  have hp : Measurable p := measurable_euclideanBridgePath ι κ t x y
  have hi := bridgeWeight_integrable (bridgeNoiseLaw ι) G hG V hV M hbound t p hp
  have hi0 := bridgeWeight_integrable (bridgeNoiseLaw ι) G hG (fun _ => 0)
    measurable_const 0 (by simp) t p hp
  have hb (noise : ι → Defs.Paths.Noise) : pathWeight G V t (p noise) ≤
      Real.exp (M*t.val) * pathWeight G (fun _ => 0) t (p noise) := by
    by_cases hs : ∀ s, p noise s ∈ G
    · rw [pathWeight_zero, if_pos hs, mul_one]
      exact pathWeight_le_exp G V M hbound t (p noise)
        (timePotential_integrable V hV M hbound _ (p noise).continuous.measurable)
    · simp only [pathWeight, if_neg hs, mul_zero, le_refl]
  have hI := integral_mono hi (hi0.const_mul (Real.exp (M*t.val))) hb
  rw [integral_const_mul] at hI
  rw [fieldKernel_norm_eq κ hκ, fieldKernel_norm_eq κ hκ]
  calc
    _ ≤ gaussianDensity ι κ t x y * (Real.exp (M*t.val) *
        ∫ noise, pathWeight G (fun _ => 0) t (p noise) ∂bridgeNoiseLaw ι) :=
      mul_le_mul_of_nonneg_left hI (gaussianDensity_nonneg ι κ hκ t x y)
    _ = _ := by dsimp [p, euclideanBridgePath]; ring

theorem fieldKernel_norm_le_gaussian (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Euclidean ι)) (hG : IsOpen G) (V : Euclidean ι → ℝ)
    (hV : Measurable V) (M : ℝ) (hbound : ∀ x, |V x| ≤ M)
    (t : Defs.Paths.Duration) (x y : Euclidean ι) :
    ‖euclideanKernel ι κ G V t x y‖ ≤
      Real.exp (M*t.val) * gaussianDensity ι κ t x y := by
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := by
    unfold bridgeNoiseLaw Defs.Paths.noiseLaw
    infer_instance
  have hI := bridgeWeight_integral_le (bridgeNoiseLaw ι) G hG V hV M hbound t
    (euclideanBridgePath ι κ t x y) (measurable_euclideanBridgePath ι κ t x y)
  rw [fieldKernel_norm_eq κ hκ]
  exact (mul_le_mul_of_nonneg_left hI (gaussianDensity_nonneg ι κ hκ t x y)).trans_eq
    (mul_comm _ _)

theorem fieldKernel_uniform_bound (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Euclidean ι)) (hG : IsOpen G) (V : Euclidean ι → ℝ)
    (hV : Measurable V) (M : ℝ) (hbound : ∀ x, |V x| ≤ M)
    (t : Defs.Paths.Duration) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖euclideanKernel ι κ G V t x y‖ ≤ C := by
  let A := ∏ i, Real.rpow (4 * Real.pi * κ i * t.val) (-1 / 2 : ℝ)
  have ht := t.property.le
  have hbase (i : ι) : 0 ≤ 4 * Real.pi * κ i * t.val := by
    have hk := (hκ i).le
    positivity
  have hA : 0 ≤ A := Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hbase i) _
  refine ⟨Real.exp (M*t.val)*A, mul_nonneg (Real.exp_nonneg _) hA, ?_⟩
  intro x y
  apply (fieldKernel_norm_le_gaussian κ hκ G hG V hV M hbound t x y).trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  dsimp only [gaussianDensity, A]
  apply Finset.prod_le_prod₀
  · intro i _
    exact mul_nonneg (Real.rpow_nonneg (hbase i) _) (Real.exp_nonneg _)
  · intro i _
    apply mul_le_of_le_one_right (Real.rpow_nonneg (hbase i) _)
    apply Real.exp_le_one_iff.mpr
    have hk := (hκ i).le
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

end SFLean.Full.W.UFK11S
