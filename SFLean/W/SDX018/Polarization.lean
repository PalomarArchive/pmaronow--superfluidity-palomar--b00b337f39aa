module

public import SFLean.Full.Thermal.Sandwich.Gram
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped BigOperators Topology ComplexOrder Matrix
open SFLean.Full.Thermal.Sandwich

namespace SFLean.Full.W.SDX018

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem linear_polarization (T : H →L[ℂ] H) (x y : H) :
    inner ℂ (T x) (T y) =
      (((‖T (x + y)‖ ^ 2 : ℝ) : ℂ) - ((‖T (x - y)‖ ^ 2 : ℝ) : ℂ) +
        (((‖T (x - Complex.I • y)‖ ^ 2 : ℝ) : ℂ) -
          ((‖T (x + Complex.I • y)‖ ^ 2 : ℝ) : ℂ)) * Complex.I) / 4 := by
  simpa [map_add, map_sub, map_smul, RCLike.I] using
    (inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (T x) (T y))

theorem differentiableAt_inner_map (T : ℝ → H →L[ℂ] H) (s : ℝ)
    (h : ∀ f, DifferentiableAt ℝ (fun t => ‖T t f‖ ^ 2) s) (x y : H) :
    DifferentiableAt ℝ (fun t => inner ℂ (T t x) (T t y)) s := by
  simp_rw [linear_polarization]
  exact ((((h (x + y)).hasDerivAt.ofReal_comp.sub
    (h (x - y)).hasDerivAt.ofReal_comp).add
    (((h (x - Complex.I • y)).hasDerivAt.ofReal_comp.sub
      (h (x + Complex.I • y)).hasDerivAt.ofReal_comp).mul_const Complex.I)).div_const
        (4 : ℂ)).differentiableAt

theorem gram_derivative_hermitian {k : ℕ} (T : ℝ → H →L[ℂ] H)
    (v : Fin k → H) (D : Matrix (Fin k) (Fin k) ℂ) (s : ℝ)
    (hD : ∀ i j, HasDerivAt (fun t => gram (fun r => T t (v r)) i j) (D i j) s) :
    D.IsHermitian := by
  apply Matrix.IsHermitian.ext_iff.mpr
  intro i j
  apply HasDerivAt.unique _ (hD i j)
  simpa only [gram, RCLike.star_def, inner_conj_symm] using (hD j i).star

theorem gram_quadratic {k : ℕ} (v : Fin k → H) (z : Fin k → ℂ) :
    star z ⬝ᵥ (gram v *ᵥ z) = ((‖∑ i, z i • v i‖ ^ 2 : ℝ) : ℂ) := by
  calc
    _ = inner ℂ (∑ i, z i • v i) (∑ i, z i • v i) := by
      simp only [dotProduct, Matrix.mulVec, gram, sum_inner, inner_sum,
        inner_smul_left, inner_smul_right, Pi.star_apply, RCLike.star_def,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by simp

theorem hasDerivAt_gram_quadratic {k : ℕ} (T : ℝ → H →L[ℂ] H)
    (v : Fin k → H) (D : Matrix (Fin k) (Fin k) ℂ) (s : ℝ)
    (hD : ∀ i j, HasDerivAt (fun t => gram (fun r => T t (v r)) i j) (D i j) s)
    (z : Fin k → ℂ) :
    HasDerivAt (fun t => star z ⬝ᵥ (gram (fun r => T t (v r)) *ᵥ z))
      (star z ⬝ᵥ (D *ᵥ z)) s := by
  simpa only [dotProduct, Matrix.mulVec, Pi.star_apply] using
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        (hD i j).mul_const (z j)).const_mul (star (z i)))

end SFLean.Full.W.SDX018
