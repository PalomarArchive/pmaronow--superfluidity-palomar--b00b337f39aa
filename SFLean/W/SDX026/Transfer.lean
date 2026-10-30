module

public import SFLean.Full.Thermal.Sandwich.Kernels
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal

namespace SFLean.Full.W.SDX026

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {s t : Set Y}

theorem bounded_mul_memLp {a f : Y → ℂ} (ha : Measurable a)
    (hb : ∃ R : ℝ, ∀ x, ‖a x‖ ≤ R) (hf : MemLp f 2 μ) :
    MemLp (fun x => a x * f x) 2 μ := by
  obtain ⟨R, hR⟩ := hb
  exact (memLp_top_of_bound ha.aestronglyMeasurable R (Filter.Eventually.of_forall hR)).mul hf

theorem indicator_memLp_transfer (hs : MeasurableSet s) (ht : MeasurableSet t)
    {f : Y → ℂ} (hf : MemLp f 2 (μ.restrict t)) :
    MemLp (t.indicator f) 2 (μ.restrict s) :=
  ((memLp_indicator_iff_restrict ht).2 hf).restrict s

theorem integrable_indicator_swap (hs : MeasurableSet s) (ht : MeasurableSet t)
    (f : Y → ℂ) :
    Integrable (s.indicator f) (μ.restrict t) ↔
      Integrable (t.indicator f) (μ.restrict s) := by
  simp only [integrable_indicator_iff hs, integrable_indicator_iff ht, IntegrableOn,
    Measure.restrict_restrict hs, Measure.restrict_restrict ht, inter_comm]

theorem integral_indicator_swap (hs : MeasurableSet s) (ht : MeasurableSet t)
    (f : Y → ℂ) :
    (∫ x, s.indicator f x ∂μ.restrict t) =
      ∫ x, t.indicator f x ∂μ.restrict s := by
  rw [integral_indicator hs, integral_indicator ht, Measure.restrict_restrict hs,
    Measure.restrict_restrict ht, inter_comm]

theorem weighted_restrict_inner (hs : MeasurableSet s) (ht : MeasurableSet t)
    (a : Y → ℝ) (f : Lp ℂ 2 (μ.restrict s)) (g : Lp ℂ 2 (μ.restrict t)) :
    (∫ x, inner ℂ ((a x : ℂ) * s.indicator (fun y => f y) x) (g x) ∂μ.restrict t) =
      ∫ x, inner ℂ (f x) (t.indicator (fun y => (a y : ℂ) * g y) x) ∂μ.restrict s := by
  classical
  calc
    _ = ∫ x, s.indicator (fun y => inner ℂ (f y) ((a y : ℂ) * g y)) x
        ∂μ.restrict t := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        by_cases hx : x ∈ s
        · simp [hx, inner_smul_left, inner_smul_right, mul_comm, mul_left_comm, mul_assoc]
        · simp [hx]
    _ = ∫ x, t.indicator (fun y => inner ℂ (f y) ((a y : ℂ) * g y)) x
        ∂μ.restrict s := integral_indicator_swap hs ht _
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        by_cases hx : x ∈ t <;> simp [hx]

open SFLean.Full.Thermal.Sandwich

variable {X : Type*} [MeasurableSpace X] {N C : ℕ}

theorem amplitude_measurable (B : ColorGeometry X N C) (hB : ColorBounds B)
    (σ : Assignment N C) : Measurable (colorAmplitude B σ) := by
  unfold colorAmplitude
  apply Finset.measurable_prod
  intro i hi
  cases hσ : σ i with
  | none => simpa only [hσ] using
      (measurable_const : Measurable (fun _ : Configuration X N => (1 : ℝ)))
  | some n => exact measurable_const.mul ((hB.2.1 n).comp (measurable_pi_apply i))

theorem amplitude_bounded (B : ColorGeometry X N C) (hB : ColorBounds B)
    (σ : Assignment N C) : ∃ R : ℝ, ∀ x, |colorAmplitude B σ x| ≤ R := by
  classical
  choose R hR using hB.2.2.1
  refine ⟨∏ i, match σ i with
    | none => 1
    | some n => |Real.sqrt (B.weight n)| * max (R n) 0, ?_⟩
  intro x
  rw [colorAmplitude, Finset.abs_prod]
  apply Finset.prod_le_prod₀
  · intro i hi
    exact abs_nonneg _
  · intro i hi
    cases hσ : σ i with
    | none => simp [hσ]
    | some n =>
      simp only [hσ, abs_mul]
      exact mul_le_mul_of_nonneg_left ((hR n (x i)).trans (le_max_left _ _))
        (abs_nonneg _)

theorem complex_amplitude_bounded (B : ColorGeometry X N C) (hB : ColorBounds B)
    (σ : Assignment N C) : ∃ R : ℝ, ∀ x, ‖(colorAmplitude B σ x : ℂ)‖ ≤ R := by
  simpa only [Complex.norm_real, Real.norm_eq_abs] using amplitude_bounded B hB σ

end SFLean.Full.W.SDX026
