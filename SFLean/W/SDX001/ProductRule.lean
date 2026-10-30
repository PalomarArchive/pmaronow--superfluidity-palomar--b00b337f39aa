module

public import SFLean.Full.Thermal.Sandwich.ColoredForms
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped BigOperators

namespace SFLean.Full.W.SDX001

open SFLean.Full.Thermal.Sandwich

lemma exponential_inner_cancel (s : ℝ) (u v : ℂ) :
    inner ℂ ((Real.exp s : ℂ) * u) ((Real.exp (-s) : ℂ) * v) = inner ℂ u v := by
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  have he : (Real.exp (-s) : ℂ) * (Real.exp s : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      Complex.ofReal_one]
  calc
    _ = ((Real.exp (-s) : ℂ) * (Real.exp s : ℂ)) * (v * starRingEnd ℂ u) := by ring
    _ = _ := by rw [he, one_mul]

lemma real_inner_opposite_shifts (r : ℝ) (u v : ℂ) :
    (inner ℂ (u + (r : ℂ) * v) (u + (-r : ℝ) * v)).re =
      ‖u‖ ^ 2 - r ^ 2 * ‖v‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [RCLike.inner_apply, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  ring

variable {X : Type*} [MeasurableSpace X] {N C d : ℕ}

def sectorDensity (B : ColorGeometry X N C) (c₁ : ℝ) (σ : Assignment N C)
    (grad : SectorSpace B σ → (Fin N × Fin d) → SectorSpace B σ)
    (f g : SectorSpace B σ) (x : Configuration X N) : ℝ :=
  (∑ i, kineticCoefficient c₁ σ i *
    ∑ j, (inner ℂ (grad f (i,j) x) (grad g (i,j) x)).re) +
      sectorGap B σ * (inner ℂ (f x) (g x)).re

lemma inner_re_integral {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (f g : Lp ℂ 2 μ) :
    (inner ℂ f g).re = ∫ x, (inner ℂ (f x) (g x)).re ∂μ := by
  rw [L2.inner_def]
  exact (integral_re (L2.integrable_inner (𝕜 := ℂ) f g)).symm

lemma sectorDensity_integrable (B : ColorGeometry X N C) (c₁ : ℝ)
    (σ : Assignment N C)
    (grad : SectorSpace B σ → (Fin N × Fin d) → SectorSpace B σ)
    (f g : SectorSpace B σ) :
    Integrable (sectorDensity B c₁ σ grad f g) (B.law.restrict (colorAllowed B σ)) := by
  apply Integrable.add
  · exact integrable_finsetSum _ fun i _ =>
      (integrable_finsetSum _ fun j _ =>
        (L2.integrable_inner (𝕜 := ℂ) (grad f (i,j)) (grad g (i,j))).re).const_mul _
  · exact (L2.integrable_inner (𝕜 := ℂ) f g).re.const_mul _

lemma sectorPair_re_integral (B : ColorGeometry X N C) (c₁ : ℝ)
    (σ : Assignment N C)
    (grad : SectorSpace B σ → (Fin N × Fin d) → SectorSpace B σ)
    (f g : SectorSpace B σ) :
    (sectorKineticPair B c₁ σ grad f g).re =
      ∫ x, sectorDensity B c₁ σ grad f g x ∂B.law.restrict (colorAllowed B σ) := by
  have hj (i : Fin N) (j : Fin d) :
      Integrable (fun x => (inner ℂ (grad f (i,j) x) (grad g (i,j) x)).re)
        (B.law.restrict (colorAllowed B σ)) :=
    (L2.integrable_inner (𝕜 := ℂ) (grad f (i,j)) (grad g (i,j))).re
  have hi (i : Fin N) := (integrable_finsetSum Finset.univ (fun j _ => hj i j)).const_mul
    (kineticCoefficient c₁ σ i)
  have hfg : Integrable (fun x => (inner ℂ (f x) (g x)).re)
      (B.law.restrict (colorAllowed B σ)) := (L2.integrable_inner (𝕜 := ℂ) f g).re
  simp only [sectorKineticPair, sectorDensity, Complex.add_re, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [integral_add (integrable_finsetSum Finset.univ (fun i _ => hi i))
    (hfg.const_mul (sectorGap B σ))]
  congr 1
  · rw [integral_finsetSum Finset.univ (fun i _ => hi i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul, integral_finsetSum Finset.univ (fun j _ => hj i j)]
    congr 1
    exact Finset.sum_congr rfl fun j _ => inner_re_integral _ _ _
  · rw [integral_const_mul, ← inner_re_integral]

lemma real_inner_mul_self (r : ℝ) (u : ℂ) :
    (inner ℂ u ((r : ℂ) * u)).re = r * ‖u‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp only [RCLike.inner_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

lemma weighted_shift_bound (c c₁ t b : ℝ) (u v : ℂ) (hc : c ≤ c₁) :
    c * (inner ℂ u u).re - t ^ 2 * (c₁ * b ^ 2 * ‖v‖ ^ 2) ≤
      c * (‖u‖ ^ 2 - t ^ 2 * b ^ 2 * ‖v‖ ^ 2) := by
  rw [show (inner ℂ u u).re = ‖u‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) u]
  have h := mul_le_mul_of_nonneg_right hc
    (mul_nonneg (sq_nonneg b) (sq_nonneg ‖v‖))
  have ht := mul_le_mul_of_nonneg_left h (sq_nonneg t)
  nlinarith

theorem SectorProductRuleFromGradientsStatement_holds
    (B : ColorGeometry X N C) {J : Assignment N C → Type*}
    (c₁ : ℝ) (core : ∀ σ, Set (SectorJet (d := d) B σ))
    (K : ∀ σ, Hamiltonian (SectorSpace B σ) (J σ))
    (A G : ∀ σ, SectorSpace B σ →L[ℂ] SectorSpace B σ)
    (grad : ∀ σ, SectorSpace B σ → (Fin N × Fin d) → SectorSpace B σ)
    (da : X → Fin d → ℝ) :
    SectorProductRuleFromGradientsStatement B c₁ core K A G grad da := by
  intro hc hid hexp hfield hchain σ
  refine ⟨fun t f hf => (hchain σ t f hf).1, ?_⟩
  intro t f hf
  have hp := (hchain σ t f hf).1
  have hm := (hchain σ (-t) f hf).1
  have hpt : ∀ᵐ x ∂B.law.restrict (colorAllowed B σ),
      sectorDensity B c₁ σ (grad σ) f f x -
        t ^ 2 * (inner ℂ (f x) (G σ f x)).re ≤
      sectorDensity B c₁ σ (grad σ) (multiplier (A σ) t f)
        (multiplier (A σ) (-t) f) x := by
    have hgradp := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      (hchain σ t f hf).2 i j
    have hgradm := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      (hchain σ (-t) f hf).2 i j
    filter_upwards [hexp σ t f, hexp σ (-t) f, hfield σ f, hgradp, hgradm]
      with x hfp hfm hgf hgp hgm
    have hg (i : Fin N) (j : Fin d) :
        (inner ℂ (grad σ (multiplier (A σ) t f) (i,j) x)
          (grad σ (multiplier (A σ) (-t) f) (i,j) x)).re =
        ‖grad σ f (i,j) x‖ ^ 2 - t ^ 2 * da (x i) j ^ 2 * ‖f x‖ ^ 2 := by
      rw [hgp i j, hgm i j]
      simp only [neg_mul]
      rw [exponential_inner_cancel, real_inner_opposite_shifts, mul_pow]
    have hfg : inner ℂ (multiplier (A σ) t f x) (multiplier (A σ) (-t) f x) =
        inner ℂ (f x) (f x) := by
      rw [hfp, hfm, neg_mul, exponential_inner_cancel]
    have hG : (inner ℂ (f x) (G σ f x)).re =
        gradientField c₁ da x * ‖f x‖ ^ 2 := by
      rw [hgf, real_inner_mul_self]
    have hcoeff (i : Fin N) : kineticCoefficient c₁ σ i ≤ c₁ := by
      cases hi : σ i with
      | none => simpa [kineticCoefficient, hi] using hc
      | some n => simp [kineticCoefficient, hi]
    have he (i : Fin N) (j : Fin d) :
        kineticCoefficient c₁ σ i * (inner ℂ (grad σ f (i,j) x) (grad σ f (i,j) x)).re -
          t ^ 2 * (c₁ * da (x i) j ^ 2 * ‖f x‖ ^ 2) ≤
        kineticCoefficient c₁ σ i *
          (inner ℂ (grad σ (multiplier (A σ) t f) (i,j) x)
            (grad σ (multiplier (A σ) (-t) f) (i,j) x)).re := by
      rw [hg]
      exact weighted_shift_bound _ _ _ _ _ _ (hcoeff i)
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => he i j
    simp only [Finset.sum_sub_distrib] at hs
    rw [sectorDensity, sectorDensity, hfg, hG, gradientField]
    convert add_le_add_right hs (sectorGap B σ * (inner ℂ (f x) (f x)).re) using 1 <;>
      simp only [Finset.mul_sum, Finset.sum_mul] <;> ring
  have hGint : Integrable (fun x => (inner ℂ (f x) (G σ f x)).re)
      (B.law.restrict (colorAllowed B σ)) := (L2.integrable_inner (𝕜 := ℂ) f (G σ f)).re
  have hint := integral_mono_ae
    ((sectorDensity_integrable B c₁ σ (grad σ) f f).sub
      (hGint.const_mul (t ^ 2)))
    (sectorDensity_integrable B c₁ σ (grad σ)
      (multiplier (A σ) t f) (multiplier (A σ) (-t) f)) hpt
  simp only [Pi.sub_apply] at hint
  rw [integral_sub (sectorDensity_integrable B c₁ σ (grad σ) f f)
    (hGint.const_mul (t ^ 2)),
    integral_const_mul, ← inner_re_integral, ← sectorPair_re_integral,
    ← sectorPair_re_integral] at hint
  simpa only [formValue, (hid σ).2.2 f hf f hf,
    (hid σ).2.2 _ hp _ hm] using hint

end SFLean.Full.W.SDX001
