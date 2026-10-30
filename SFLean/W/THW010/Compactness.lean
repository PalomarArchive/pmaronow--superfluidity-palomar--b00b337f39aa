module

-- Finite-rank estimates adapted from OAI/Analysis/QuantumTrace/Basic.lean,
-- openai/math, Apache-2.0; specialized to the vendored density square root.
public import OAI.Analysis.HardSphere.Density.DensityOperators
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.LinearMap

@[expose] public section

noncomputable section

open Filter ContinuousLinearMap InnerProductSpace
open scoped Topology BigOperators

namespace SFLean.Full.W.THW010

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {ι : Type*}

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

theorem norm_le_sqrt_basis_sum (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] F)
    {τ : ℝ} (ht : HasSum (fun i => ‖T (b i)‖ ^ 2) τ) :
    ‖T‖ ≤ Real.sqrt τ := by
  have hn : 0 ≤ τ := ht.nonneg (fun i => sq_nonneg _)
  apply T.opNorm_le_bound (Real.sqrt_nonneg _)
  intro x
  apply nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [← pow_two, ← pow_two, mul_pow, Real.sq_sqrt hn]
  exact norm_apply_sq_le_basis_sum b T ht x

def basisApprox (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] F) (s : Finset ι) : E →L[ℂ] F :=
  ∑ i ∈ s, rankOne ℂ (T (b i)) (b i)

theorem basisApprox_apply_basis (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] F)
    (s : Finset ι) (j : ι) [Decidable (j ∈ s)] :
    basisApprox b T s (b j) = if j ∈ s then T (b j) else 0 := by
  classical
  simp only [basisApprox, sum_apply, rankOne_apply, orthonormal_iff_ite.mp b.orthonormal]
  simp

theorem basisApprox_isCompactOperator (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] F)
    (s : Finset ι) : IsCompactOperator (basisApprox b T s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [basisApprox] using (isCompactOperator_zero : IsCompactOperator (0 : E →L[ℂ] F))
  | @insert j s hj hs =>
    rw [basisApprox, Finset.sum_insert hj]
    apply IsCompactOperator.add _ hs
    rw [rankOne_def']
    exact (isCompactOperator_of_locallyCompactSpace_rng
      (toSpanSingleton ℂ (T (b j)))).comp_clm (innerSL ℂ (b j))

theorem basisApprox_norm_sub_le (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] F)
    {τ : ℝ} (ht : HasSum (fun i => ‖T (b i)‖ ^ 2) τ) (s : Finset ι) :
    ‖T - basisApprox b T s‖ ≤ Real.sqrt (τ - ∑ i ∈ s, ‖T (b i)‖ ^ 2) := by
  classical
  apply norm_le_sqrt_basis_sum b
  have hfin : HasSum (fun i => if i ∈ s then ‖T (b i)‖ ^ 2 else 0)
      (∑ i ∈ s, ‖T (b i)‖ ^ 2) := by
    have hh := (hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ι)
      (f := fun i => if i ∈ s then ‖T (b i)‖ ^ 2 else 0)
      (s := s) (by intro i hi; simp [hi]))
    simpa using hh
  convert! ht.sub hfin using 1
  ext i
  simp only [sub_apply, basisApprox_apply_basis]
  split_ifs <;> simp

theorem compact_of_summable_basis_norm_sq [CompleteSpace F]
    (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] F)
    (ht : Summable (fun i => ‖T (b i)‖ ^ 2)) : IsCompactOperator T := by
  have hlim : Tendsto (fun s : Finset ι => basisApprox b T s) atTop (𝓝 T) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hzero : Tendsto (fun s : Finset ι =>
        Real.sqrt ((∑' i, ‖T (b i)‖ ^ 2) - ∑ i ∈ s, ‖T (b i)‖ ^ 2)) atTop (𝓝 0) := by
      convert! Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub ht.hasSum) using 1
      simp
    apply squeeze_zero (fun _ => norm_nonneg _) ?_ hzero
    intro s
    rw [norm_sub_rev]
    exact basisApprox_norm_sub_le b T ht.hasSum s
  exact isCompactOperator_of_tendsto hlim
    (Eventually.of_forall (fun s => basisApprox_isCompactOperator b T s))

theorem density_isCompact [CompleteSpace E] (A : OAI.HardSphere.Density.Operator E) :
    IsCompactOperator A.toCLM := by
  have hroot : IsCompactOperator A.root :=
    compact_of_summable_basis_norm_sq (OAI.HardSphere.Density.basis E) A.root
      A.root_hasSum.summable
  have heq : A.root ∘L A.root = A.toCLM := by
    simpa only [ContinuousLinearMap.mul_def] using A.root_sq
  rw [← heq]
  exact hroot.comp_clm _

end SFLean.Full.W.THW010
