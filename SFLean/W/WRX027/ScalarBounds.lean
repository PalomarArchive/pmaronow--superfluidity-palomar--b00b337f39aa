module

public import SFLean.Full.Response.TraceNodes
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section

noncomputable section

namespace SFLean.Full.W.WRX027

open SFLean.Full.Defs SFLean.Full.Operators
open scoped BigOperators

theorem norm_exp_linear_derivative (ℓ : R3 →L[ℝ] ℝ) (j : ℕ) (x : R3) :
    ‖iteratedFDeriv ℝ j (fun y => (Real.exp (ℓ y) : ℂ)) x‖ ≤
      Real.exp (ℓ x) * ‖ℓ‖ ^ j := by
  have he : ‖iteratedFDeriv ℝ j Real.exp (ℓ x)‖ = Real.exp (ℓ x) := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have h := congrFun (iteratedDeriv_exp_const_mul j 1) (ℓ x)
    simp only [one_mul, one_pow] at h
    rw [h, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  change ‖iteratedFDeriv ℝ j (Complex.ofRealLI ∘ (Real.exp ∘ ℓ)) x‖ ≤ _
  rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left
      (Real.contDiff_exp.comp ℓ.contDiff).contDiffAt le_rfl]
  rw [ℓ.iteratedFDeriv_comp_right (Real.contDiff_exp (n := j)) x le_rfl]
  simpa [he] using
    (iteratedFDeriv ℝ j Real.exp (ℓ x)).norm_compContinuousLinearMap_le (fun _ => ℓ)

theorem exp_linear_contDiff (ℓ : R3 →L[ℝ] ℝ) (n : ℕ) :
    ContDiff ℝ n (fun x => (Real.exp (ℓ x) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp ℓ.contDiff)

theorem norm_exp_sum_derivative (d : ℕ) (ℓ : Fin d → R3 →L[ℝ] ℝ) (e A M : ℝ)
    (hℓ : ∀ i, ‖ℓ i‖ ≤ A) (j : ℕ) (x : R3) (hx : ∀ i, ℓ i x ≤ M) :
    ‖iteratedFDeriv ℝ j
      (fun y => (Real.exp e : ℂ) * ∑ i, (Real.exp (ℓ i y) : ℂ)) x‖ ≤
      Real.exp e * d * A ^ j * Real.exp M := by
  have hs : ContDiff ℝ j (fun y => ∑ i, (Real.exp (ℓ i y) : ℂ)) :=
    ContDiff.sum (fun i _ => exp_linear_contDiff (ℓ i) j)
  change ‖iteratedFDeriv ℝ j
    (fun y => (Real.exp e : ℂ) • ∑ i, (Real.exp (ℓ i y) : ℂ)) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' hs.contDiffAt, norm_smul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos e)]
  rw [iteratedFDeriv_fun_sum_apply (fun i _ => (exp_linear_contDiff (ℓ i) j).contDiffAt)]
  calc
    Real.exp e * ‖∑ i, iteratedFDeriv ℝ j (fun y => (Real.exp (ℓ i y) : ℂ)) x‖
        ≤ Real.exp e * ∑ i, ‖iteratedFDeriv ℝ j (fun y => (Real.exp (ℓ i y) : ℂ)) x‖ := by
          gcongr
          exact norm_sum_le _ _
    _ ≤ Real.exp e * ∑ i : Fin d, (Real.exp M * A ^ j) := by
      gcongr with i
      exact (norm_exp_linear_derivative (ℓ i) j x).trans
        (mul_le_mul (Real.exp_le_exp.mpr (hx i)) (pow_le_pow_left₀ (norm_nonneg _) (hℓ i) _)
          (pow_nonneg (norm_nonneg _) _) (Real.exp_pos M).le)
    _ = Real.exp e * d * A ^ j * Real.exp M := by simp; ring

theorem gaussian_exponent_bound (N : ℕ) (L : Length) (β : Paths.Duration)
    (E r : ℝ) (hE : 0 ≤ E) :
    2 * β.val * Real.sqrt (N * E) / L.val * r ≤
      β.val * E / 2 + 2 * β.val * N * r ^ 2 / L.val ^ 2 := by
  have hβ := β.property
  have hL := L.property
  have hs : (β.val * Real.sqrt (N * E) * r / L.val) ^ 2 ≤
      (β.val * E / 2) * (2 * β.val * N * r ^ 2 / L.val ^ 2) := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg N) hE)]
    ring_nf
    exact le_rfl
  have h := two_mul_le_add_of_sq_le_mul
    (show 0 ≤ β.val * E / 2 by positivity)
    (show 0 ≤ 2 * β.val * N * r ^ 2 / L.val ^ 2 by positivity) hs
  convert h using 1
  ring

theorem momentum_functional_norm (N : ℕ) (L : Length) (β : Paths.Duration)
    (E : ℝ) (p : R3) (hp : ‖p‖ ≤ Real.sqrt (N * E)) :
    ‖(-2 * β.val / L.val) • innerSL ℝ p‖ ≤
      2 * β.val * Real.sqrt (N * E) / L.val := by
  have hβ := β.property
  have hL := L.property
  have hc : |-2 * β.val / L.val| = 2 * β.val / L.val := by
    rw [abs_div, abs_mul, abs_of_pos hβ, abs_of_pos hL]
    norm_num
  rw [norm_smul, Real.norm_eq_abs, innerSL_apply_norm, hc]
  calc
    2 * β.val / L.val * ‖p‖ ≤ 2 * β.val / L.val * Real.sqrt (N * E) := by
      gcongr
    _ = _ := by ring

theorem momentum_functional_le (N : ℕ) (L : Length) (β : Paths.Duration)
    (E r : ℝ) (hE : 0 ≤ E) (p : R3)
    (hp : ‖p‖ ≤ Real.sqrt (N * E)) (x : R3) (hx : ‖x‖ ≤ r) :
    ((-2 * β.val / L.val) • innerSL ℝ p) x ≤
      β.val * E / 2 + 2 * β.val * N * r ^ 2 / L.val ^ 2 := by
  calc
    ((-2 * β.val / L.val) • innerSL ℝ p) x
        ≤ ‖((-2 * β.val / L.val) • innerSL ℝ p) x‖ := le_abs_self _
    _ ≤ ‖(-2 * β.val / L.val) • innerSL ℝ p‖ * ‖x‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ (2 * β.val * Real.sqrt (N * E) / L.val) * r :=
      mul_le_mul (momentum_functional_norm N L β E p hp) hx (norm_nonneg _) (by
        have hβ := β.property
        have hL := L.property
        positivity)
    _ ≤ _ := gaussian_exponent_bound N L β E r hE

end SFLean.Full.W.WRX027
