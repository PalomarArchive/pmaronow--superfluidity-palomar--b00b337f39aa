module

public import SFLean.Full.Entropy.Sectors
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order

@[expose] public section

namespace SFLean.Full.W.ENW023
noncomputable section
open SFLean.Full.Entropy
open SFLean.Full.Entropy.Vendor.QuantumTrace
open scoped BigOperators Topology ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {I J : Type*}

theorem diagonal_mixture {k : ℕ} (a : HilbertBasis I ℂ E) (w : Fin k → ℝ)
    (T : Fin k → E →L[ℂ] E) (j : I) :
    diagonal a (mixture w T) j = ∑ i, w i * diagonal a (T i) j := by
  simp [diagonal, mixture, inner_sum, inner_smul_right_eq_smul]

theorem mixture_density [CompleteSpace E] {k : ℕ} (a : HilbertBasis I ℂ E) (w : Fin k → ℝ)
    (T : Fin k → E →L[ℂ] E) (hw : ProbabilityWeights w)
    (hT : ∀ i, Density a (T i)) : Density a (mixture w T) := by
  constructor
  · apply ContinuousLinearMap.nonneg_iff_isPositive.mp
    exact Finset.sum_nonneg (fun i _ => smul_nonneg (hw.1 i)
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr (hT i).1))
  · have h := hasSum_sum (s := Finset.univ) (fun i _ => (hT i).2.mul_left (w i))
    simpa only [← diagonal_mixture, mul_one, hw.2] using h

theorem component_le_mixture [CompleteSpace E] {k : ℕ} (w : Fin k → ℝ)
    (T : Fin k → E →L[ℂ] E) (hw : ∀ i, 0 ≤ w i)
    (hT : ∀ i, (T i).IsPositive) (i : Fin k) : w i • T i ≤ mixture w T := by
  exact Finset.single_le_sum (fun j _ => smul_nonneg (hw j)
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr (hT j))) (Finset.mem_univ i)

theorem diagonal_eigen (b : HilbertBasis I ℂ E) {A : E →L[ℂ] E} {d : I → ℝ}
    (he : ∀ i, A (b i) = (d i : ℂ) • b i) (i : I) : diagonal b A i = d i := by
  rw [diagonal, he, inner_smul_right, inner_self_eq_norm_sq_to_K,
    b.orthonormal.norm_eq_one]
  norm_num

theorem diagonal_le_norm (b : HilbertBasis I ℂ E) (A : E →L[ℂ] E) (i : I) :
    diagonal b A i ≤ ‖A‖ := by
  calc
    _ ≤ ‖inner ℂ (b i) (A (b i))‖ := Complex.re_le_norm _
    _ ≤ ‖b i‖ * ‖A (b i)‖ := norm_inner_le_norm _ _
    _ ≤ ‖b i‖ * (‖A‖ * ‖b i‖) :=
      mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
    _ = ‖A‖ := by rw [b.orthonormal.norm_eq_one]; ring

theorem weighted_diagonal_summable (b : HilbertBasis I ℂ E) (A : E →L[ℂ] E)
    (hA : A.IsPositive) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : Summable p) :
    Summable (fun i => p i * diagonal b A i) := by
  apply Summable.of_nonneg_of_le
    (fun i => mul_nonneg (hp i) (hA.re_inner_nonneg_right _))
    (fun i => mul_le_mul_of_nonneg_left (diagonal_le_norm b A i) (hp i))
    (hs.mul_right ‖A‖)

theorem trace_switch (b : HilbertBasis I ℂ E) (c : HilbertBasis J ℂ E)
    (T A : E →L[ℂ] E) (p : I → ℝ) (d : J → ℝ)
    (hA : A.IsPositive) (hp : ∀ i, 0 ≤ p i) (hs : Summable p)
    (heT : ∀ i, T (b i) = (p i : ℂ) • b i)
    (heA : ∀ j, A (c j) = (d j : ℂ) • c j) :
    HasSum (fun j => d j * diagonal c T j) (∑' i, p i * diagonal b A i) := by
  have hd (j : J) : 0 ≤ d j := by
    rw [← diagonal_eigen c heA j]
    exact hA.re_inner_nonneg_right _
  have hh : HasSum (fun ij : I × J => p ij.1 *
      (d ij.2 * ‖inner ℂ (c ij.2) (b ij.1)‖ ^ 2))
      (∑' i, p i * diagonal b A i) := by
    exact StochasticOverlap.hasSum_prod_nonneg
      (v := fun ij : I × J => p ij.1 * (d ij.2 * ‖inner ℂ (c ij.2) (b ij.1)‖ ^ 2))
      (c := fun i => p i * diagonal b A i)
      (fun ij => mul_nonneg (hp ij.1) (mul_nonneg (hd ij.2) (sq_nonneg _)))
      (fun i => (hasSum_quadratic_eigenbasis c A d heA (b i)).mul_left (p i))
      (weighted_diagonal_summable b A hA p hp hs).hasSum
  apply ((Equiv.prodComm J I).hasSum_iff.mpr hh).prod_fiberwise
  intro j
  change HasSum _ (d j * (inner ℂ (c j) (T (c j))).re)
  convert (hasSum_quadratic_eigenbasis b T p heT (c j)).mul_left (d j) using 1
  funext i
  dsimp
  rw [norm_inner_symm]
  ring

end
end SFLean.Full.W.ENW023
