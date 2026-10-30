module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Tactic

@[expose] public section

/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0; see LICENSE in this directory.
Provenance: openai/math, commit 1581d4cbdd69a0faf34b2089614fe2a814316a6a.
Source: OAI/Analysis/QuantumTrace/Basic.lean, lines 12–174.
Port: namespace relocation, restricted imports, dependency pruning and file splitting.
-/

namespace SFLean.Full.Entropy.Vendor.QuantumTrace
noncomputable section
open scoped BigOperators ComplexConjugate ENNReal Topology

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {ι κ : Type*}

def diagonalTrace (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] E) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (inner ℂ (b i) (T (b i))).re

omit [CompleteSpace E] in
theorem basis_hasSum_norm_sq (b : HilbertBasis ι ℂ E) (x : E) :
    HasSum (fun i => ‖inner ℂ (b i) x‖ ^ 2) (‖x‖ ^ 2) := by
  have h := (b.hasSum_inner_mul_inner x x).mapL Complex.reCLM
  convert! h using 1
  · ext i
    simp only [Complex.reCLM_apply]
    conv_rhs => rw [← inner_conj_symm x (b i), Complex.conj_mul']
    simp [← Complex.ofReal_pow]
  · simp [← Complex.ofReal_pow]

omit [CompleteSpace E] in
theorem basis_tsum_enorm_sq (b : HilbertBasis ι ℂ E) (x : E) :
    (∑' i, ENNReal.ofReal (‖inner ℂ (b i) x‖ ^ 2)) =
      ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (basis_hasSum_norm_sq b x).summable,
    (basis_hasSum_norm_sq b x).tsum_eq]

theorem sqrt_inner_eq {T : E →L[ℂ] E} (hT : T.IsPositive) (x : E) :
    (inner ℂ x (T x)).re = ‖CFC.sqrt T x‖ ^ 2 := by
  have hn : 0 ≤ T := ContinuousLinearMap.nonneg_iff_isPositive.mpr hT
  have hs : (CFC.sqrt T).IsSymmetric :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T)).isSymmetric
  have he : CFC.sqrt T (CFC.sqrt T x) = T x := by
    simpa [pow_two] using congrArg (fun A : E →L[ℂ] E => A x) (CFC.sq_sqrt T hn)
  have hr : inner ℂ x (CFC.sqrt T (CFC.sqrt T x)) =
      inner ℂ (CFC.sqrt T x) (CFC.sqrt T x) := by
    exact (hs x (CFC.sqrt T x)).symm
  rw [← he, hr]
  simp [← Complex.ofReal_pow]

theorem diagonalTrace_eq_sqrt (b : HilbertBasis ι ℂ E)
    {T : E →L[ℂ] E} (hT : T.IsPositive) :
    diagonalTrace b T = ∑' i, ENNReal.ofReal (‖CFC.sqrt T (b i)‖ ^ 2) := by
  simp only [diagonalTrace, sqrt_inner_eq hT]

omit [CompleteSpace E] in
theorem sum_norm_sq_basis_independent (b : HilbertBasis ι ℂ E) (c : HilbertBasis κ ℂ E)
    (T : E →L[ℂ] E) (hT : T.IsSymmetric) :
    (∑' i, ENNReal.ofReal (‖T (b i)‖ ^ 2)) =
      ∑' j, ENNReal.ofReal (‖T (c j)‖ ^ 2) := by
  calc
    _ = ∑' i, ∑' j, ENNReal.ofReal (‖inner ℂ (c j) (T (b i))‖ ^ 2) := by
      simp only [basis_tsum_enorm_sq]
    _ = ∑' j, ∑' i, ENNReal.ofReal (‖inner ℂ (c j) (T (b i))‖ ^ 2) := ENNReal.tsum_comm
    _ = ∑' j, ∑' i, ENNReal.ofReal (‖inner ℂ (b i) (T (c j))‖ ^ 2) := by
      congr 1; ext j
      congr 1; ext i
      have he : inner ℂ (c j) (T (b i)) = inner ℂ (T (c j)) (b i) :=
        (hT (c j) (b i)).symm
      rw [he, norm_inner_symm]
    _ = _ := by simp only [basis_tsum_enorm_sq]

theorem diagonalTrace_basis_independent (b : HilbertBasis ι ℂ E)
    (c : HilbertBasis κ ℂ E) {T : E →L[ℂ] E} (hT : T.IsPositive) :
    diagonalTrace b T = diagonalTrace c T := by
  rw [diagonalTrace_eq_sqrt b hT, diagonalTrace_eq_sqrt c hT]
  apply sum_norm_sq_basis_independent
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T)).isSymmetric

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {ι : Type*}

theorem quadratic_le_trace_mul_norm_sq (b : HilbertBasis ι ℂ E)
    {T : E →L[ℂ] E} (hT : T.IsPositive) {τ : ℝ}
    (ht : HasSum (fun i => (inner ℂ (b i) (T (b i))).re) τ) (x : E) :
    (inner ℂ x (T x)).re ≤ τ * ‖x‖ ^ 2 := by
  let S := CFC.sqrt T
  have hs : S.IsSymmetric :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T)).isSymmetric
  have ht' : HasSum (fun i => ‖S (b i)‖ ^ 2) τ := by
    simpa only [sqrt_inner_eq hT] using ht
  rw [sqrt_inner_eq hT, ← (basis_hasSum_norm_sq b (S x)).tsum_eq,
    ← ht'.tsum_eq, ← tsum_mul_right]
  apply Summable.tsum_le_tsum
  · intro i
    have he : inner ℂ (b i) (S x) = inner ℂ (S (b i)) x := (hs (b i) x).symm
    rw [he]
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) (S (b i)) x) 2
  · exact (basis_hasSum_norm_sq b (S x)).summable
  · exact ht'.summable.mul_right _

theorem operator_le_trace_smul_id (b : HilbertBasis ι ℂ E)
    {T : E →L[ℂ] E} (hT : T.IsPositive) {τ : ℝ}
    (ht : HasSum (fun i => (inner ℂ (b i) (T (b i))).re) τ) :
    T ≤ (τ : ℂ) • ContinuousLinearMap.id ℂ E := by
  rw [ContinuousLinearMap.le_def]
  refine ⟨?_, ?_⟩
  · exact (LinearMap.IsSymmetric.smul (by simp) LinearMap.IsSymmetric.id).sub hT.isSymmetric
  · intro x
    change 0 ≤ (inner ℂ (((τ : ℂ) • ContinuousLinearMap.id ℂ E - T) x) x).re
    rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left, inner_smul_left,
      hT.inner_left_eq_inner_right x x]
    simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using
      sub_nonneg.mpr (quadratic_le_trace_mul_norm_sq b hT ht x)

theorem norm_le_trace (b : HilbertBasis ι ℂ E)
    {T : E →L[ℂ] E} (hT : T.IsPositive) {τ : ℝ}
    (ht : HasSum (fun i => (inner ℂ (b i) (T (b i))).re) τ) : ‖T‖ ≤ τ := by
  have hn : 0 ≤ τ := ht.nonneg (fun i => hT.re_inner_nonneg_right (b i))
  have h := CStarAlgebra.norm_le_norm_of_le_of_nonneg
    (operator_le_trace_smul_id b hT ht) (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT)
  apply h.trans
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
  exact mul_le_of_le_one_right hn ContinuousLinearMap.norm_id_le

end

section
open Filter

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {ι : Type*}

omit [CompleteSpace E] [CompleteSpace F] in
theorem norm_apply_sq_le_basis_sum (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] F)
    {τ : ℝ} (ht : HasSum (fun i => ‖T (b i)‖ ^ 2) τ) (x : E) :
    ‖T x‖ ^ 2 ≤ τ * ‖x‖ ^ 2 := by
  have hlim := ((T.hasSum (b.hasSum_repr x)).norm).pow 2
  apply le_of_tendsto hlim
  apply Eventually.of_forall
  intro s
  simp only [map_smul]
  calc
    ‖∑ i ∈ s, b.repr x i • T (b i)‖ ^ 2 ≤
        (∑ i ∈ s, ‖b.repr x i‖ * ‖T (b i)‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa only [norm_smul] using norm_sum_le s (fun i => b.repr x i • T (b i))
    _ ≤ (∑ i ∈ s, ‖b.repr x i‖ ^ 2) * (∑ i ∈ s, ‖T (b i)‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq s _ _
    _ ≤ ‖x‖ ^ 2 * τ := by
      apply mul_le_mul
      · simpa only [b.repr_apply_apply] using b.orthonormal.sum_inner_products_le x (s := s)
      · simpa only [ht.tsum_eq] using ht.summable.sum_le_tsum s (fun _ _ => sq_nonneg _)
      · exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      · exact sq_nonneg _
    _ = _ := mul_comm _ _

omit [CompleteSpace E] [CompleteSpace F] in
theorem norm_le_sqrt_basis_sum (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] F)
    {τ : ℝ} (ht : HasSum (fun i => ‖T (b i)‖ ^ 2) τ) :
    ‖T‖ ≤ Real.sqrt τ := by
  have hn : 0 ≤ τ := ht.nonneg (fun i => sq_nonneg _)
  apply T.opNorm_le_bound (Real.sqrt_nonneg _)
  intro x
  apply nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [← pow_two, ← pow_two, mul_pow, Real.sq_sqrt hn]
  exact norm_apply_sq_le_basis_sum b T ht x

end
end
end SFLean.Full.Entropy.Vendor.QuantumTrace
