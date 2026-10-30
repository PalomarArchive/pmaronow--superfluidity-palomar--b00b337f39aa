module

public import SFLean.Full.Entropy.Vendor.CompactSpectral
public import SFLean.Full.Entropy.Vendor.EntropyOperator

@[expose] public section

/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0; see LICENSE in this directory.
Provenance: openai/math, commit 1581d4cbdd69a0faf34b2089614fe2a814316a6a.
Source: OAI/Analysis/QuantumTrace/Basic.lean, lines 357–427.
Port: namespace relocation, restricted imports, dependency pruning and file splitting.
-/

namespace SFLean.Full.Entropy.Vendor.QuantumTrace
noncomputable section
open scoped BigOperators ComplexConjugate ENNReal Topology

section

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {ι κ : Type*}

theorem hasSum_trace_basis (b : HilbertBasis ι ℂ E) (c : HilbertBasis κ ℂ E)
    {T : E →L[ℂ] E} (hp : T.IsPositive) {τ : ℝ}
    (ht : HasSum (fun i => (inner ℂ (b i) (T (b i))).re) τ) :
    HasSum (fun i => (inner ℂ (c i) (T (c i))).re) τ := by
  have hnB (i : ι) : 0 ≤ (inner ℂ (b i) (T (b i))).re := hp.re_inner_nonneg_right _
  have hnC (i : κ) : 0 ≤ (inner ℂ (c i) (T (c i))).re := hp.re_inner_nonneg_right _
  have hb : diagonalTrace b T = ENNReal.ofReal τ := by
    rw [diagonalTrace, ← ENNReal.ofReal_tsum_of_nonneg hnB ht.summable, ht.tsum_eq]
  have hc : diagonalTrace c T = ENNReal.ofReal τ :=
    (diagonalTrace_basis_independent b c hp).symm.trans hb
  have hn : τ ≥ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds ht
    (Filter.Eventually.of_forall (fun s => Finset.sum_nonneg (fun i _ => hp.re_inner_nonneg_right (b i))))
  have hfin : (∑' i, ENNReal.ofReal (inner ℂ (c i) (T (c i))).re) ≠ ⊤ := by
    rw [← diagonalTrace, hc]
    exact ENNReal.ofReal_ne_top
  have hh := ENNReal.hasSum_toReal hfin
  simp only [ENNReal.toReal_ofReal (hnC _)] at hh
  have he : (∑' i, (inner ℂ (c i) (T (c i))).re) = τ := by
    rw [← ENNReal.toReal_ofReal hn, ← hc, diagonalTrace, ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    simp only [ENNReal.toReal_ofReal (hnC _)]
  exact he ▸ hh

theorem exists_positive_eigenbasis (b : HilbertBasis ι ℂ E)
    {T : E →L[ℂ] E} (hp : T.IsPositive) {τ : ℝ}
    (ht : HasSum (fun i => (inner ℂ (b i) (T (b i))).re) τ) :
    ∃ (J : Type u) (c : HilbertBasis J ℂ E) (p : J → ℝ),
      (∀ j, 0 ≤ p j) ∧ HasSum p τ ∧ ∀ j, T (c j) = (p j : ℂ) • c j := by
  obtain ⟨J, c, e, he⟩ := exists_eigenbasis
    (compact_of_positive_finite_trace b hp ht.summable) hp.isSymmetric
  have hie (j : J) : inner ℂ (c j) (T (c j)) = e j := by
    rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K, c.orthonormal.norm_eq_one]
    simp
  have her (j : J) : (e j).re ≥ 0 := by
    rw [← hie]
    exact hp.re_inner_nonneg_right _
  have hec (j : J) : (e j).re = e j := by
    have hr := hp.isSymmetric.conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (he j), c.orthonormal.ne_zero j⟩)
    apply Complex.ext
    · rfl
    · have := congrArg Complex.im hr
      simp only [Complex.conj_im] at this
      simpa using (show (0 : ℝ) = (e j).im by linarith)
  refine ⟨J, c, fun j => (e j).re, her, ?_, ?_⟩
  · simpa only [hie] using hasSum_trace_basis b c hp ht
  · intro j
    rw [hec, he]

omit [CompleteSpace E] in

theorem hasSum_quadratic_eigenbasis (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] E)
    (p : ι → ℝ) (he : ∀ j, T (b j) = (p j : ℂ) • b j) (x : E) :
    HasSum (fun j => p j * ‖inner ℂ (b j) x‖ ^ 2) (inner ℂ x (T x)).re := by
  have hh := ((T.hasSum (b.hasSum_repr x)).mapL (innerSL ℂ x)).mapL Complex.reCLM
  convert! hh using 1
  ext j
  simp only [Complex.reCLM_apply, innerSL_apply_apply, b.repr_apply_apply,
    ContinuousLinearMap.map_smul, he, smul_eq_mul]
  rw [← inner_conj_symm x (b j)]
  have hn := Complex.mul_conj (inner ℂ (b j) x)
  rw [← mul_assoc, mul_right_comm, hn]
  simp [Complex.normSq_eq_norm_sq, -Complex.ofReal_pow, mul_comm]

end
end
end SFLean.Full.Entropy.Vendor.QuantumTrace
