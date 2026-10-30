module

-- Eigenbasis construction adapted from OAI/Analysis/QuantumTrace/Basic.lean,
-- openai/math, Apache-2.0; specialized to the vendored density operator.
public import SFLean.W.THW010.Compactness

@[expose] public section

noncomputable section

open ContinuousLinearMap Module.End Submodule
open scoped Topology BigOperators

namespace SFLean.Full.W.THW010

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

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

theorem density_positive_eigenbasis (A : OAI.HardSphere.Density.Operator E) :
    ∃ (J : Type u) (b : HilbertBasis J ℂ E) (p : J → ℝ),
      (∀ j, 0 ≤ p j) ∧ HasSum p 1 ∧ ∀ j, A.toCLM (b j) = (p j : ℂ) • b j := by
  have hp := ContinuousLinearMap.nonneg_iff_isPositive.mp A.positive
  obtain ⟨J, b, e, he⟩ := exists_eigenbasis (density_isCompact A) hp.isSymmetric
  have hie (j : J) : inner ℂ (b j) (A.toCLM (b j)) = e j := by
    rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one]
    simp
  have her (j : J) : (e j).re ≥ 0 := by
    rw [← hie]
    exact hp.re_inner_nonneg_right _
  have hec (j : J) : ((e j).re : ℂ) = e j := by
    have hr := hp.isSymmetric.conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (he j), b.orthonormal.ne_zero j⟩)
    apply Complex.ext
    · rfl
    · have hi := congrArg Complex.im hr
      simp only [Complex.conj_im] at hi
      simpa using (show (0 : ℝ) = (e j).im by linarith)
  refine ⟨J, b, fun j => (e j).re, her, ?_, ?_⟩
  · have htrace := A.trace_independent b
    have hsum : Summable (fun j => (inner ℂ (b j) (A.toCLM (b j))).re) := by
      by_contra h
      exact one_ne_zero (htrace.symm.trans (tsum_eq_zero_of_not_summable h))
    have ht : HasSum (fun j => (inner ℂ (b j) (A.toCLM (b j))).re) 1 :=
      htrace ▸ hsum.hasSum
    simpa only [hie] using ht
  · intro j
    rw [hec, he]

omit [CompleteSpace E] in
theorem eigenbasis_hasSum_pair {J : Type*} (b : HilbertBasis J ℂ E)
    (T : E →L[ℂ] E) (p : J → ℝ)
    (he : ∀ j, T (b j) = (p j : ℂ) • b j) (u v : E) :
    HasSum (fun j => (p j : ℂ) * inner ℂ u (b j) * inner ℂ (b j) v)
      (inner ℂ u (T v)) := by
  have hh := (T.hasSum (b.hasSum_repr v)).mapL (innerSL ℂ u)
  convert! hh using 1
  ext j
  simp only [innerSL_apply_apply, b.repr_apply_apply, map_smul, he]
  ring

end SFLean.Full.W.THW010
