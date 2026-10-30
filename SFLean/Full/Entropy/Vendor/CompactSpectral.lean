module

public import SFLean.Full.Entropy.Vendor.TraceBasics

@[expose] public section

/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0; see LICENSE in this directory.
Provenance: openai/math, commit 1581d4cbdd69a0faf34b2089614fe2a814316a6a.
Source: OAI/Analysis/QuantumTrace/Basic.lean, lines 176–290.
Port: namespace relocation, restricted imports, dependency pruning and file splitting.
-/

namespace SFLean.Full.Entropy.Vendor.QuantumTrace
noncomputable section
open scoped BigOperators ComplexConjugate ENNReal Topology

section
open Filter ContinuousLinearMap InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {ι : Type*}

def basisApprox (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] F) (s : Finset ι) : E →L[ℂ] F :=
  ∑ i ∈ s, rankOne ℂ (T (b i)) (b i)

omit [CompleteSpace E] [CompleteSpace F] in
theorem basisApprox_apply_basis (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] F)
    (s : Finset ι) (j : ι) [Decidable (j ∈ s)] : basisApprox b T s (b j) = if j ∈ s then T (b j) else 0 := by
  classical
  simp only [basisApprox, sum_apply, rankOne_apply, orthonormal_iff_ite.mp b.orthonormal]
  simp

omit [CompleteSpace E] [CompleteSpace F] in
theorem basisApprox_isCompactOperator (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] F)
    (s : Finset ι) : IsCompactOperator (basisApprox b T s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [basisApprox] using (isCompactOperator_zero : IsCompactOperator (0 : E →L[ℂ] F))
  | @insert j s hj hs =>
    rw [basisApprox, Finset.sum_insert hj]
    apply IsCompactOperator.add _ hs
    rw [rankOne_def']
    exact (isCompactOperator_of_locallyCompactSpace_rng (toSpanSingleton ℂ (T (b j)))).comp_clm (innerSL ℂ (b j))

omit [CompleteSpace E] [CompleteSpace F] in
theorem basisApprox_norm_sub_le (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] F)
    {τ : ℝ} (ht : HasSum (fun i => ‖T (b i)‖ ^ 2) τ) (s : Finset ι) :
    ‖T - basisApprox b T s‖ ≤ Real.sqrt (τ - ∑ i ∈ s, ‖T (b i)‖ ^ 2) := by
  classical
  apply norm_le_sqrt_basis_sum b
  have hfin : HasSum (fun i => if i ∈ s then ‖T (b i)‖ ^ 2 else 0)
      (∑ i ∈ s, ‖T (b i)‖ ^ 2) := by
    have hh := (hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ι) (f := fun i => if i ∈ s then ‖T (b i)‖ ^ 2 else 0)
      (s := s) (by intro i hi; simp [hi]))
    simpa using hh
  convert! ht.sub hfin using 1
  ext i
  simp only [sub_apply, basisApprox_apply_basis]
  split_ifs <;> simp

omit [CompleteSpace E] in
theorem compact_of_summable_basis_norm_sq (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] F)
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

end

section
open ContinuousLinearMap Module.End Submodule
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {ι : Type*}

theorem compact_of_positive_finite_trace (b : HilbertBasis ι ℂ E)
    {T : E →L[ℂ] E} (hT : T.IsPositive)
    (ht : Summable (fun i => (inner ℂ (b i) (T (b i))).re)) : IsCompactOperator T := by
  have hs : IsCompactOperator (CFC.sqrt T : E →L[ℂ] E) := compact_of_summable_basis_norm_sq b _
    (by simpa only [sqrt_inner_eq hT] using ht)
  have he : (CFC.sqrt T) ∘L CFC.sqrt T = T := by
    simpa only [pow_two, ContinuousLinearMap.mul_def] using CFC.sq_sqrt T
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT)
  rw [← he]
  exact hs.comp_clm _

theorem exists_eigenbasis {T : E →L[ℂ] E} (hc : IsCompactOperator T)
    (hs : T.IsSymmetric) :
    ∃ (J : Type u) (b : HilbertBasis J ℂ E) (e : J → ℂ),
      ∀ j, T (b j) = e j • b j := by
  classical
  let S (μ : ℂ) := eigenspace T.toLinearMap μ
  let α (μ : ℂ) := Classical.choose (exists_hilbertBasis ℂ (S μ))
  let b (μ : ℂ) : HilbertBasis (α μ) ℂ (S μ) :=
    Classical.choose (Classical.choose_spec (exists_hilbertBasis ℂ (S μ)))
  let v : (Σ μ, α μ) → E := fun a => (b a.1 a.2 : E)
  have hv : Orthonormal ℂ v :=
    hs.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal (fun μ => (b μ).orthonormal)
  have hsp : (span ℂ (Set.range v))ᗮ = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro x hx
    have hzero (μ : ℂ) (y : S μ) : inner ℂ x (y : E) = 0 := by
      have hi (i : α μ) : inner ℂ x ((b μ i : S μ) : E) = 0 := by
        exact (mem_orthogonal' _ _).mp hx _ (subset_span ⟨⟨μ, i⟩, rfl⟩)
      have hh := ((innerSL ℂ x).comp (S μ).subtypeL).hasSum ((b μ).hasSum_repr y)
      simpa [ContinuousLinearMap.comp_apply, hi] using hh.tsum_eq.symm
    have hx' : x ∈ (⨆ μ, eigenspace T.toLinearMap μ)ᗮ := by
      rw [← iInf_orthogonal]
      apply (mem_iInf _).mpr
      intro μ
      rw [mem_orthogonal']
      intro y hy
      exact hzero μ ⟨y, hy⟩
    rwa [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs] at hx'
  refine ⟨Σ μ, α μ, HilbertBasis.mkOfOrthogonalEqBot hv hsp, Sigma.fst, ?_⟩
  intro j
  simp only [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact mem_eigenspace_iff.mp (b j.1 j.2).property

end
end
end SFLean.Full.Entropy.Vendor.QuantumTrace
