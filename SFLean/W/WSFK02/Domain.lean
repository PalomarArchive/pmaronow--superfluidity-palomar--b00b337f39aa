module

public import SFLean.Full.Contrib.WSFK.Residuals
public import SFLean.W.SDX021.FormDomain
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.InnerProductSpace.StarOrder

@[expose] public section

/-! Shifted energy defects and preservation of the full spectral form domain. -/

noncomputable section
set_option autoImplicit false
open Set Filter ContinuousLinearMap
open scoped Topology

namespace SFLean.Full.W.WSFK02
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.WSFK

variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem inner_self_re (x : H) : (inner ℂ x x).re = ‖x‖^2 :=
  (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm

theorem positive_quadratic_bound (A B : H →L[ℂ] H) (c : ℝ)
    (hA : IsSelfAdjoint A) (hB : B.IsPositive) (hAB : Commute A B)
    (hbound : ∀ x, ‖A x‖ ≤ c * ‖x‖) (x : H) :
    (inner ℂ (A x) (B (A x))).re ≤ c^2 * (inner ℂ x (B x)).re := by
  let D : H →L[ℂ] H := ((c^2 : ℝ) : ℂ) • 1 - A * A
  have hsym := isSelfAdjoint_iff_isSymmetric.mp hA
  have hD : D.IsPositive := by
    apply ContinuousLinearMap.isPositive_def'.mpr
    constructor
    · exact ((show IsSelfAdjoint ((c^2 : ℝ) : ℂ) by simp [IsSelfAdjoint]).smul
        (IsSelfAdjoint.one _)).sub (hA.commute_iff hA |>.mp (Commute.refl A))
    · intro y
      have hn := pow_le_pow_left₀ (norm_nonneg _) (hbound y) 2
      have he : inner ℂ (A (A y)) y = inner ℂ (A y) (A y) := hsym (A y) y
      change 0 ≤ (inner ℂ (D y) y).re
      simp only [D, sub_apply, smul_apply, one_apply_eq_self, mul_apply_eq_comp,
        inner_sub_left, inner_smul_left, he, Complex.conj_ofReal,
        Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, inner_self_re]
      nlinarith [hn]
  have hcomm : Commute B D := by
    exact ((Commute.one_right B).smul_right _).sub_right
      (hAB.symm.mul_right hAB.symm)
  have hp := (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (Commute.mul_nonneg (ContinuousLinearMap.nonneg_iff_isPositive.mpr hB)
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr hD) hcomm)).re_inner_nonneg_right x
  change 0 ≤ (inner ℂ x ((B * D) x)).re at hp
  have he : inner ℂ x (B (A (A x))) = inner ℂ (A x) (B (A x)) := by
    rw [show B (A (A x)) = A (B (A x)) from congrArg (fun T : H →L[ℂ] H => T (A x)) hAB.eq.symm]
    exact (hsym x (B (A x))).symm
  have hh : 0 ≤ c^2 * (inner ℂ x (B x)).re -
      (inner ℂ (A x) (B (A x))).re := by
    simpa only [D, mul_apply_eq_comp, sub_apply, smul_apply, one_apply_eq_self,
      map_sub, map_smul, inner_sub_right, inner_smul_right, he,
      Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using hp
  linarith

theorem one_sub_positive (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (hbound : ∀ x, ‖A x‖ ≤ ‖x‖) : (1 - A).IsPositive := by
  apply ContinuousLinearMap.isPositive_def'.mpr
  refine ⟨(IsSelfAdjoint.one _).sub hA, ?_⟩
  intro x
  change 0 ≤ (inner ℂ ((1 - A) x) x).re
  have h := (Complex.re_le_norm (inner ℂ (A x) x)).trans
    ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg x)))
  simp only [sub_apply, one_apply_eq_self, inner_sub_left, Complex.sub_re, inner_self_re]
  nlinarith

def shiftedDefect (P : ℝ → H →L[ℂ] H) (M s : ℝ) : H →L[ℂ] H :=
  1 - (Real.exp (-M*s) : ℂ) • P s

omit [CompleteSpace H] in
theorem shiftedDefect_pair (P : ℝ → H →L[ℂ] H) (M s : ℝ) (g : H) :
    (inner ℂ g (shiftedDefect P M s g)).re =
      ‖g‖^2 - Real.exp (-M*s) * (inner ℂ g (P s g)).re := by
  simp only [shiftedDefect, sub_apply, one_apply_eq_self, smul_apply,
    inner_sub_right, inner_smul_right, Complex.sub_re, inner_self_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem shiftedDefect_positive (K : Hamiltonian H I)
    (P : ℝ → H →L[ℂ] H) (M : ℝ) (hP : SpectralEnergyFamily K P M)
    (s : ℝ) (hs : 0 ≤ s) : (shiftedDefect P M s).IsPositive := by
  apply one_sub_positive
  · exact (show IsSelfAdjoint (Real.exp (-M*s) : ℂ) from Complex.conj_ofReal _).smul
      (hP.2.2.2.1 s hs)
  · intro x
    calc
      ‖(Real.exp (-M*s) : ℂ) • P s x‖ = Real.exp (-M*s) * ‖P s x‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      _ ≤ Real.exp (-M*s) * (Real.exp (M*s) * ‖x‖) :=
        mul_le_mul_of_nonneg_left (hP.2.2.2.2.1 s hs x) (Real.exp_nonneg _)
      _ = ‖x‖ := by rw [← mul_assoc, ← Real.exp_add]; simp

theorem semigroup_commute (K : Hamiltonian H I)
    (P : ℝ → H →L[ℂ] H) (M : ℝ) (hP : SpectralEnergyFamily K P M)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) : Commute (P t) (P s) := by
  change (P t).comp (P s) = (P s).comp (P t)
  rw [← hP.2.1 t s ht hs, ← hP.2.1 s t hs ht, add_comm t s]

theorem energy_domain_preserved (K : Hamiltonian H I)
    (P : ℝ → H →L[ℂ] H) (M : ℝ) (hP : SpectralEnergyFamily K P M)
    (t : ℝ) (ht : 0 ≤ t) (g : H) (hg : g ∈ formDomain K) :
    P t g ∈ formDomain K := by
  obtain ⟨C, hC, hCg⟩ := (hP.2.2.2.2.2.1 g).mpr hg
  apply (hP.2.2.2.2.2.1 (P t g)).mp
  refine ⟨Real.exp (M*t)^2 * C, mul_nonneg (sq_nonneg _) hC, ?_⟩
  intro s hs hs1
  have hcomm : Commute (P t) (shiftedDefect P M s) :=
    (Commute.one_right _).sub_right
      ((semigroup_commute K P M hP s t hs.le ht).smul_right _)
  have h := positive_quadratic_bound (P t) (shiftedDefect P M s)
    (Real.exp (M*t)) (hP.2.2.2.1 t ht)
    (shiftedDefect_positive K P M hP s hs.le) hcomm
    (hP.2.2.2.2.1 t ht) g
  rw [shiftedDefect_pair, shiftedDefect_pair] at h
  apply h.trans
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left (hCg s hs hs1) (sq_nonneg (Real.exp (M*t)))

end SFLean.Full.W.WSFK02
