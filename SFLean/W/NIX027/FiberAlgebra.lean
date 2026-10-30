module

public import SFLean.Full.Normal.TrialNodes
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace SFLean.Full.W.NIX027
open SFLean.Full.Operators SFLean.Full.Normal

theorem character_norm (L : Length) (p : Fin 3 → ℤ) (y : Torus L) :
    ‖character L p y‖ = 1 := by
  simp [character, Complex.norm_exp]

theorem orbital_function_real (n : ℕ) (L : Length) (a : ℝ)
    (Z : Configuration (n + 1) L) : (orbitalFunction n L a Z).im = 0 := rfl

theorem orbital_gradient_real_of_nodes
    (hw : OrbitalWeakStatement) (hr : RealWeakGradientStatement)
    (n : ℕ) (L : Length) (a : ℝ) (ha : 0 < a) (he : exclusion n L a < 1) :
    ∀ᵐ Z ∂torusLaw (n + 1) L, ∀ q, (orbitalGradient n L a q Z).im = 0 :=
  hr (n + 1) L (orbitalFunction n L a) (orbitalGradient n L a)
    (hw n L a ha he).1 (orbital_function_real n L a)

theorem new_coordinate_norm_sq (u d χ : ℂ) (r φ : ℝ) (hχ : ‖χ‖ = 1) :
    ‖u * (d + Complex.I * (r : ℂ) * (φ : ℂ)) * χ‖ ^ 2 =
      ‖u‖ ^ 2 * (‖d‖ ^ 2 + r ^ 2 * φ ^ 2 + 2 * r * φ * d.im) := by
  simp only [norm_mul, mul_pow, hχ, mul_one, Complex.sq_norm,
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem new_coordinate_norm_sq_of_real (u d χ : ℂ) (r φ : ℝ)
    (hχ : ‖χ‖ = 1) (hd : d.im = 0) :
    ‖u * (d + Complex.I * (r : ℂ) * (φ : ℂ)) * χ‖ ^ 2 =
      ‖u‖ ^ 2 * (‖d‖ ^ 2 + r ^ 2 * φ ^ 2) := by
  rw [new_coordinate_norm_sq u d χ r φ hχ, hd]
  ring

theorem old_coordinate_norm_sq (u v d χ : ℂ) (φ : ℝ) (hχ : ‖χ‖ = 1) :
    ‖((φ : ℂ) * v + u * d) * χ‖ ^ 2 =
      φ ^ 2 * ‖v‖ ^ 2 + ‖u‖ ^ 2 * ‖d‖ ^ 2 +
        2 * (conj v * u * ((φ : ℂ) * d)).re := by
  simp only [norm_mul, hχ, mul_one, Complex.sq_norm,
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

section Fiber
variable {α : Type*} [MeasurableSpace α] (μ : Measure α)
variable (φ : α → ℝ) (d χ : α → ℂ) (u v : ℂ) (r : ℝ)

theorem old_coordinate_integral
    (hφ : Integrable (fun y => φ y ^ 2) μ)
    (hnorm : (∫ y, φ y ^ 2 ∂μ) = 1)
    (hd : MemLp d 2 μ)
    (hcross : Integrable (fun y => (φ y : ℂ) * d y) μ)
    (hzero : (∫ y, (φ y : ℂ) * d y ∂μ) = 0)
    (hχ : ∀ y, ‖χ y‖ = 1) :
    Integrable (fun y => ‖((φ y : ℂ) * v + u * d y) * χ y‖ ^ 2) μ ∧
    (∫ y, ‖((φ y : ℂ) * v + u * d y) * χ y‖ ^ 2 ∂μ) =
      ‖v‖ ^ 2 + ‖u‖ ^ 2 * ∫ y, ‖d y‖ ^ 2 ∂μ := by
  have hd2 : Integrable (fun y => ‖d y‖ ^ 2) μ :=
    hd.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hc : Integrable (fun y => 2 * (conj v * u * ((φ y : ℂ) * d y)).re) μ := by
    simpa only [RCLike.re_eq_complex_re] using
      (hcross.const_mul (conj v * u)).re.const_mul 2
  have hre : (∫ y, (conj v * u * ((φ y : ℂ) * d y)).re ∂μ) =
      (∫ y, conj v * u * ((φ y : ℂ) * d y) ∂μ).re := by
    simpa only [RCLike.re_eq_complex_re] using integral_re (hcross.const_mul (conj v * u))
  have he : (fun y => ‖((φ y : ℂ) * v + u * d y) * χ y‖ ^ 2) =
      fun y => φ y ^ 2 * ‖v‖ ^ 2 + ‖u‖ ^ 2 * ‖d y‖ ^ 2 +
        2 * (conj v * u * ((φ y : ℂ) * d y)).re := by
    funext y
    exact old_coordinate_norm_sq u v (d y) (χ y) (φ y) (hχ y)
  rw [he]
  refine ⟨((hφ.mul_const (‖v‖ ^ 2)).add (hd2.const_mul (‖u‖ ^ 2))).add hc, ?_⟩
  have hs := integral_add ((hφ.mul_const (‖v‖ ^ 2)).add (hd2.const_mul (‖u‖ ^ 2))) hc
  have hs' := integral_add (hφ.mul_const (‖v‖ ^ 2)) (hd2.const_mul (‖u‖ ^ 2))
  simp only [Pi.add_apply] at hs hs'
  rw [hs, hs',
    integral_mul_const, integral_const_mul, integral_const_mul,
    hre, integral_const_mul, hnorm, hzero]
  simp

theorem new_coordinate_integral
    (hφ : Integrable (fun y => φ y ^ 2) μ)
    (hnorm : (∫ y, φ y ^ 2 ∂μ) = 1)
    (hd : MemLp d 2 μ)
    (hcross : Integrable (fun y => (φ y : ℂ) * d y) μ)
    (hχ : ∀ y, ‖χ y‖ = 1) :
    Integrable (fun y =>
      ‖u * (d y + Complex.I * (r : ℂ) * (φ y : ℂ)) * χ y‖ ^ 2) μ ∧
    (∫ y, ‖u * (d y + Complex.I * (r : ℂ) * (φ y : ℂ)) * χ y‖ ^ 2 ∂μ) =
      ‖u‖ ^ 2 * ((∫ y, ‖d y‖ ^ 2 ∂μ) + r ^ 2 +
        2 * r * (∫ y, (φ y : ℂ) * d y ∂μ).im) := by
  have hd2 : Integrable (fun y => ‖d y‖ ^ 2) μ :=
    hd.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hc : Integrable (fun y => (2 * r) * ((φ y : ℂ) * d y).im) μ := by
    simpa only [RCLike.im_eq_complex_im] using hcross.im.const_mul (2 * r)
  have him : (∫ y, ((φ y : ℂ) * d y).im ∂μ) =
      (∫ y, (φ y : ℂ) * d y ∂μ).im := by
    simpa only [RCLike.im_eq_complex_im] using integral_im hcross
  have he : (fun y =>
      ‖u * (d y + Complex.I * (r : ℂ) * (φ y : ℂ)) * χ y‖ ^ 2) =
      fun y => ‖u‖ ^ 2 * (‖d y‖ ^ 2 + r ^ 2 * φ y ^ 2 +
        (2 * r) * ((φ y : ℂ) * d y).im) := by
    funext y
    rw [new_coordinate_norm_sq u (d y) (χ y) r (φ y) (hχ y)]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [he]
  refine ⟨((hd2.add (hφ.const_mul (r ^ 2))).add hc).const_mul _, ?_⟩
  have hs := integral_add (hd2.add (hφ.const_mul (r ^ 2))) hc
  have hs' := integral_add hd2 (hφ.const_mul (r ^ 2))
  simp only [Pi.add_apply] at hs hs'
  rw [integral_const_mul, hs, hs', integral_const_mul, integral_const_mul,
    him, hnorm]
  ring

theorem new_coordinate_integral_of_real
    (hφ : Integrable (fun y => φ y ^ 2) μ)
    (hnorm : (∫ y, φ y ^ 2 ∂μ) = 1)
    (hd : MemLp d 2 μ)
    (hcross : Integrable (fun y => (φ y : ℂ) * d y) μ)
    (hχ : ∀ y, ‖χ y‖ = 1) (hreal : ∀ᵐ y ∂μ, (d y).im = 0) :
    (∫ y, ‖u * (d y + Complex.I * (r : ℂ) * (φ y : ℂ)) * χ y‖ ^ 2 ∂μ) =
      ‖u‖ ^ 2 * ((∫ y, ‖d y‖ ^ 2 ∂μ) + r ^ 2) := by
  rw [(new_coordinate_integral μ φ d χ u r hφ hnorm hd hcross hχ).2]
  have hz : (∫ y, (φ y : ℂ) * d y ∂μ).im = 0 := by
    have him : (∫ y, ((φ y : ℂ) * d y).im ∂μ) =
        (∫ y, (φ y : ℂ) * d y ∂μ).im := by
      simpa only [RCLike.im_eq_complex_im] using integral_im hcross
    rw [← him]
    apply integral_eq_zero_of_ae
    filter_upwards [hreal] with y hy
    simp [Complex.mul_im, hy]
  rw [hz]
  ring

end Fiber

theorem imaginary_derivative_cross_term :
    ‖Complex.I + Complex.I * (1 : ℂ) * (1 : ℂ)‖ ^ 2 ≠
      ‖Complex.I‖ ^ 2 + (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 := by
  norm_num [Complex.sq_norm, Complex.normSq_apply]

end SFLean.Full.W.NIX027
