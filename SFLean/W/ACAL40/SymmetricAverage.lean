module

public import SFLean.W.ACAL40.Convolution
public import SFLean.W.THW039.Algebra

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff BigOperators

namespace SFLean.Full.W.ACAL40
open Thermal.Energy Thermal.Spatial
open SFLean.Full.W.THW039 (permuteConfig measurePreserving_permuteConfig)

def permutationCLM {j : ℕ} (π : Equiv.Perm (Fin j)) : Config j →L[ℝ] Config j :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (π i)

theorem permutationCLM_apply {j : ℕ} (π : Equiv.Perm (Fin j)) (X : Config j) :
    permutationCLM π X = permuteConfig π X := rfl

theorem permutation_lipschitz {j : ℕ} (π : Equiv.Perm (Fin j)) :
    LipschitzWith 1 (permuteConfig π) := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  simp only [NNReal.coe_one, one_mul]
  exact (dist_pi_le_iff dist_nonneg).mpr fun i => dist_le_pi_dist X Y (π i)

def symmetricAverage {j : ℕ} (f : Config j → ℝ) (X : Config j) : ℝ :=
  (Fintype.card (Equiv.Perm (Fin j)) : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin j), f (permuteConfig π X)

theorem symmetricAverage_symmetric {j : ℕ} (f : Config j → ℝ) :
    symmetricReal j (symmetricAverage f) := by
  intro τ X
  unfold symmetricAverage
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun π => f (permuteConfig π X))

theorem symmetricAverage_eq {j : ℕ} {f : Config j → ℝ}
    (hf : symmetricReal j f) : symmetricAverage f = f := by
  funext X
  have he (π : Equiv.Perm (Fin j)) : f (permuteConfig π X) = f X := hf π X
  simp only [symmetricAverage, he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀, one_mul]
  exact_mod_cast Fintype.card_ne_zero (α := Equiv.Perm (Fin j))

theorem symmetricAverage_smooth {j : ℕ} {f : Config j → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (symmetricAverage f) := by
  apply contDiff_const.mul
  apply ContDiff.sum
  intro π _
  exact hf.comp (permutationCLM π).contDiff

theorem symmetricAverage_bound {j : ℕ} {f : Config j → ℝ} {M : ℝ}
    (hf : ∀ X, |f X| ≤ M) (X : Config j) : |symmetricAverage f X| ≤ M := by
  have hc : 0 < (Fintype.card (Equiv.Perm (Fin j)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  rw [symmetricAverage, abs_mul, abs_inv, abs_of_pos hc]
  calc
    _ ≤ (Fintype.card (Equiv.Perm (Fin j)) : ℝ)⁻¹ *
        ∑ _π : Equiv.Perm (Fin j), M := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hc.le)
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun π _ => hf _)
    _ = M := by simp [ne_of_gt hc]

theorem symmetricAverage_lipschitz {j : ℕ} {f : Config j → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) : LipschitzWith K (symmetricAverage f) := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  have hc : 0 < (Fintype.card (Equiv.Perm (Fin j)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  rw [dist_eq_norm, symmetricAverage, symmetricAverage, ← mul_sub,
    norm_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hc, ← Finset.sum_sub_distrib]
  calc
    _ ≤ (Fintype.card (Equiv.Perm (Fin j)) : ℝ)⁻¹ *
        ∑ _π : Equiv.Perm (Fin j), (K : ℝ) * dist X Y := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hc.le)
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro π _
      simpa only [dist_eq_norm] using (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
        (by simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
          (permutation_lipschitz π).dist_le_mul X Y) K.coe_nonneg)
    _ = (K : ℝ) * dist X Y := by simp [← mul_assoc, ne_of_gt hc]

theorem symmetricAverage_derivative {j : ℕ} {f : Config j → ℝ} {X : Config j}
    (hf : ∀ π : Equiv.Perm (Fin j), DifferentiableAt ℝ f (permuteConfig π X))
    (v : Config j) :
    fderiv ℝ (symmetricAverage f) X v =
      (Fintype.card (Equiv.Perm (Fin j)) : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin j), fderiv ℝ f (permuteConfig π X) (permuteConfig π v) := by
  have hd (π : Equiv.Perm (Fin j)) :=
    (hf π).hasFDerivAt.comp X (permutationCLM π).hasFDerivAt
  have hh := (HasFDerivAt.fun_sum (u := Finset.univ) (fun π _ => hd π)).const_mul
    (Fintype.card (Equiv.Perm (Fin j)) : ℝ)⁻¹
  unfold symmetricAverage
  simpa only [Function.comp_def, smul_apply,
    sum_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    permutationCLM_apply] using congrArg (fun a : Config j →L[ℝ] ℝ => a v) hh.fderiv

theorem symmetricAverage_periodic {j : ℕ} {g : Geometry} {f : Config j → ℝ}
    (hf : periodicReal g j f) : periodicReal g j (symmetricAverage f) := by
  cases g with
  | container U => trivial
  | torus L =>
    intro z X
    apply congrArg Complex.ofReal
    unfold symmetricAverage
    congr 1
    apply Finset.sum_congr rfl
    intro π _
    exact Complex.ofReal_injective (hf (fun i c => z (π i) c) (permuteConfig π X))

end SFLean.Full.W.ACAL40
