module

public import SFLean.W.THW010.Eigenbasis
public import SFLean.Full.Operators.Fix.Reuse.OPW061.Enumeration

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology

namespace SFLean.Full.W.CRM03

theorem ordered_compact_basis
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional ℂ H) (R : H →L[ℂ] H)
    (hR : R.IsPositive) (hcompact : IsCompactOperator R) (hinj : Function.Injective R) :
    ∃ (b : HilbertBasis ℕ ℂ H) (w : ℕ → ℝ),
      (∀ k, 0 < w k) ∧ Antitone w ∧ Tendsto w atTop (𝓝 0) ∧
      ∀ k, R (b k) = (w k : ℂ) • b k := by
  classical
  obtain ⟨I, b, z, he⟩ := THW010.exists_eigenbasis hcompact hR.isSymmetric
  have hr (i : I) : ((z i).re : ℂ) = z i := by
    apply Complex.conj_eq_iff_re.mp
    exact hR.isSymmetric.conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (he i), b.orthonormal.ne_zero i⟩)
  let w : I → ℝ := fun i => (z i).re
  have hew (i : I) : R (b i) = (w i : ℂ) • b i := by rw [hr, he]
  have hw (i : I) : 0 < w i := by
    have hn : 0 ≤ w i := eigenvalue_nonneg_of_nonneg (𝕜 := ℂ) (T := R.toLinearMap)
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (hew i), b.orthonormal.ne_zero i⟩)
      hR.re_inner_nonneg_right
    refine lt_of_le_of_ne hn ?_
    intro hz
    have he0 : R (b i) = R 0 := by simp [hew, ← hz]
    exact b.orthonormal.ne_zero i (hinj he0)
  have hI : Infinite I := by
    by_contra h
    let : Finite I := not_infinite_iff_finite.mp h
    let : Fintype I := Fintype.ofFinite I
    exact hH (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)
  let := hI
  have hf := SFLean.Full.Operators.Fix.Reuse.OPW061.compact_finite_levels
    R hcompact b b.orthonormal w hw hew
  obtain ⟨p, hp⟩ := SFLean.Full.Operators.Fix.Reuse.OPW061.exists_sorted_enumeration w hw hf
  have hspan : ⊤ ≤ (Submodule.span ℂ (range (b ∘ p))).topologicalClosure := by
    rw [p.surjective.range_comp, b.dense_span]
  refine ⟨HilbertBasis.mk (b.orthonormal.comp p p.injective) hspan,
    w ∘ p, fun k => hw (p k), hp,
    SFLean.Full.Operators.Fix.Reuse.OPW061.finite_levels_tendsto_zero w hw hf p p.injective,
    ?_⟩
  intro k
  simpa using hew (p k)

end SFLean.Full.W.CRM03
