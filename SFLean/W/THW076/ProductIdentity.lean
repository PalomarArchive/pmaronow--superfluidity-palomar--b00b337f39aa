module

public import SFLean.W.THW076.Multipliers

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW076

open Thermal.Energy Thermal.Spatial

theorem weak_product_energy_of_second_domain {p : Parameters} {G : Config p.N → ℝ}
    (hG : multiplierValid p.geometry p.N G) {e : ℝ} {u : Jet p.geometry p.N}
    (hu : weakEigenvector p.geometry (radius p) p.N (fun _ => 0) e u)
    (hsecond : expOnJet hG (expOnJet hG u) ∈
      formDomain p.geometry (radius p) p.N univ true) :
    kinetic (expOnJet hG u) = e * ‖(expOnJet hG u).1‖^2 +
      ∫ X, gradientSq G X * Real.exp (2*G X) * ‖u.1 X‖^2 ∂configLaw p.geometry p.N := by
  have he := hu.2 _ hsecond
  simp only [formPair, particleSum, Finset.sum_const_zero, Complex.ofReal_zero,
    zero_mul, integral_zero, sub_zero] at he
  have hnorm (x : Scalar p.geometry p.N) : (inner ℂ x x).re = ‖x‖^2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  have hpair (q : Direction p.N) :
      (inner ℂ ((expOnJet hG (expOnJet hG u)).2 q) (u.2 q)).re =
        ‖expOnScalar hG (u.2 q)‖^2 +
          2 * (inner ℂ (expOnScalar hG (u.2 q)) (expDerivativeScalar hG q u.1)).re := by
    rw [show (inner ℂ ((expOnJet hG (expOnJet hG u)).2 q) (u.2 q)).re =
      (inner ℂ (u.2 q) ((expOnJet hG (expOnJet hG u)).2 q)).re from
        inner_re_symm (𝕜 := ℂ) _ _]
    rw [expOnJet_snd, expOnJet_snd, expOnJet_fst, map_add,
      inner_add_right, inner_add_right, ← expOnScalar_derivative_comm,
      expOnScalar_inner_right hG (u.2 q) (expOnScalar hG (u.2 q)),
      expOnScalar_inner_right hG (u.2 q) (expDerivativeScalar hG q u.1)]
    simp only [Complex.add_re, hnorm]
    ring
  have hs : (inner ℂ (expOnJet hG (expOnJet hG u)).1 u.1).re =
      ‖expOnScalar hG u.1‖^2 := by
    rw [show (inner ℂ (expOnJet hG (expOnJet hG u)).1 u.1).re =
      (inner ℂ u.1 (expOnJet hG (expOnJet hG u)).1).re from
        inner_re_symm (𝕜 := ℂ) _ _]
    rw [expOnJet_fst, expOnJet_fst, expOnScalar_inner_right hG, hnorm]
  have her := congrArg Complex.re he
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, hs, hpair] at her
  rw [← exp_derivative_norm_sum hG u.1]
  change (∑ q, ‖(expOnJet hG u).2 q‖^2) = _
  simp only [expOnJet_snd, norm_add_sq (𝕜 := ℂ), expOnJet_fst]
  rw [← her]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rfl

theorem weak_product_of_domain {p : Parameters} {G : Config p.N → ℝ}
    (hG : multiplierValid p.geometry p.N G) {e : ℝ} {u : Jet p.geometry p.N}
    (hu : weakEigenvector p.geometry (radius p) p.N (fun _ => 0) e u)
    (hfirst : expOnJet hG u ∈ formDomain p.geometry (radius p) p.N univ true)
    (hsecond : expOnJet hG (expOnJet hG u) ∈
      formDomain p.geometry (radius p) p.N univ true) :
    ∃ v ∈ formDomain p.geometry (radius p) p.N univ true,
      (∀ᵐ X ∂configLaw p.geometry p.N, v.1 X = (Real.exp (G X) : ℂ)*u.1 X) ∧
      Integrable (fun X => gradientSq G X * Real.exp (2*G X) * ‖u.1 X‖^2)
        (configLaw p.geometry p.N) ∧
      kinetic v = e*‖v.1‖^2 +
        ∫ X, gradientSq G X * Real.exp (2*G X) * ‖u.1 X‖^2 ∂configLaw p.geometry p.N := by
  exact ⟨expOnJet hG u, hfirst, expOnScalar_coe hG u.1,
    gradient_error_integrable hG u.1, weak_product_energy_of_second_domain hG hu hsecond⟩

end SFLean.Full.W.THW076
