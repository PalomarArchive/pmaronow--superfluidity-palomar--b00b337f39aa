module

public import SFLean.Full.Routes.ProbabilityNodes
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace SFLean.Full.W.RTW069

open SFLean.Full.Routes

theorem exists_small_parameter (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ κ ∈ Set.Ioc (0 : ℝ) 1, (Real.exp (κ * A) - 1) * B < 1 := by
  have hB1 : 0 < B + 1 := by linarith
  let t := Real.log (1 + 1 / (B + 1))
  have ht : 0 < t := Real.log_pos (by
    have := one_div_pos.mpr hB1
    linarith)
  refine ⟨min 1 (t / A), ⟨lt_min zero_lt_one (div_pos ht hA), min_le_left _ _⟩, ?_⟩
  have hθ : min 1 (t / A) * A ≤ t :=
    (le_div_iff₀ hA).mp (min_le_right _ _)
  have he : Real.exp (min 1 (t / A) * A) ≤ 1 + 1 / (B + 1) := by
    calc
      _ ≤ Real.exp t := Real.exp_le_exp.mpr hθ
      _ = _ := Real.exp_log (by positivity)
  calc
    (Real.exp (min 1 (t / A) * A) - 1) * B ≤ (1 / (B + 1)) * B :=
      mul_le_mul_of_nonneg_right (by linarith) hB
    _ = B / (B + 1) := by ring
    _ < 1 := (div_lt_one hB1).2 (by linarith)

theorem dominated_moment_bound
    (hExcess : ExcessStatement) {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (n : ℕ) (F : ℕ → MeasurableSpace Ω) (X : ℕ → Ω → ℝ)
    (J : Ω → ℝ) (A B C κ scale : ℝ)
    (hA : 0 ≤ A) (hκ : 0 ≤ κ) (_hscale : 0 < scale)
    (hsmall : (Real.exp (κ * A) - 1) * B < 1)
    (hadapted : adaptedBounds μ n F X B)
    (hdom : ∀ ω, J ω ≤ A * ∑ u ∈ Finset.range (n + 1), X u ω)
    (hmean : (∫ ω, ∑ u ∈ Finset.range (n + 1), X u ω ∂μ) ≤ C / scale) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (κ * J ω)) ∂μ) ≤
      ENNReal.ofReal
        (1 + (((Real.exp (κ * A) - 1) / (1 - (Real.exp (κ * A) - 1) * B)) * C) /
          scale) := by
  have hθ : 0 ≤ κ * A := mul_nonneg hκ hA
  have he := hExcess Ω μ n F X B (κ * A) hadapted hθ hsmall
  have hq : 0 ≤ (Real.exp (κ * A) - 1) / (1 - (Real.exp (κ * A) - 1) * B) :=
    div_nonneg (by linarith [Real.one_le_exp hθ]) (by linarith)
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal
        (Real.exp (κ * A * ∑ u ∈ Finset.range (n + 1), X u ω)) ∂μ := by
      apply lintegral_mono
      intro ω
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hdom ω) hκ
    _ = ENNReal.ofReal
        (∫ ω, Real.exp (κ * A * ∑ u ∈ Finset.range (n + 1), X u ω) ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal he.2.1
        (ae_of_all μ fun ω => (Real.exp_pos _).le)).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hm := mul_le_mul_of_nonneg_left hmean hq
      have hb := he.2.2
      rw [← mul_div_assoc] at hm
      linarith

theorem TestTransferStatement_holds : SFLean.Full.Routes.TestTransferStatement := by
  intro hExcess A B C hA hB hC
  obtain ⟨κ, hκ, hsmall⟩ := exists_small_parameter A B hA hB
  let q := (Real.exp (κ * A) - 1) / (1 - (Real.exp (κ * A) - 1) * B)
  have hq : 0 ≤ q :=
    div_nonneg (by linarith [Real.one_le_exp (mul_nonneg hκ.1.le hA.le)])
      (by linarith)
  refine ⟨κ, hκ, q * C, mul_nonneg hq hC, ?_⟩
  intro Ω m μ T J S scale hJ hS hscale hdom hfuture hfirst
  constructor
  · exact dominated_moment_bound hExcess μ T.horizon T.past T.hard J A B C κ scale
      hA.le hκ.1.le hscale hsmall hfuture.1 (fun ω => (hdom ω).1) hfirst.2.2.1
  · exact dominated_moment_bound hExcess μ T.horizon T.past T.soft S A B C κ scale
      hA.le hκ.1.le hscale hsmall hfuture.2 (fun ω => (hdom ω).2) hfirst.2.2.2

end SFLean.Full.W.RTW069
