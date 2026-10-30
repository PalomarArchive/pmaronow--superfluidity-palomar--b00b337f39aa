module

public import SFLean.W.ENW016.BasisIndependence

@[expose] public section

namespace SFLean.Full.W.ENW016

noncomputable section

open SFLean.Full.Entropy
open scoped BigOperators ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {d : Type*} [Fintype d] [DecidableEq d]

def finiteSpectrumOperator (u : d → E) (p : d → ℝ) : E →L[ℂ] E :=
  ∑ i, (p i : ℂ) • InnerProductSpace.rankOne ℂ (u i) (u i)

theorem finite_eigenfamily_extension (u : d → E) (hu : Orthonormal ℂ u)
    (p : d → ℝ) (hp : ∀ i, 0 ≤ p i) :
    ∃ (w : Set E) (b : HilbertBasis w ℂ E) (j : d → w) (q : w → ℝ),
      Function.Injective j ∧ (∀ i, b (j i) = u i) ∧
      Spectral b (finiteSpectrumOperator u p) q ∧ (∀ i, q (j i) = p i) ∧
      (∀ k, k ∉ Set.range j → q k = 0) ∧
      ∀ k, k ∉ Set.range j → ∀ x ∈ Submodule.span ℂ (Set.range u), inner ℂ (b k) x = 0 := by
  classical
  obtain ⟨w, b, hw, hb⟩ := hu.toSubtypeRange.exists_hilbertBasis_extension
  let j : d → w := fun i => ⟨u i, hw ⟨i, rfl⟩⟩
  have hj : Function.Injective j := fun i l h => hu.linearIndependent.injective (congrArg Subtype.val h)
  have hbji (i : d) : b (j i) = u i := by rw [hb]
  let q : w → ℝ := fun k => ∑ i, if j i = k then p i else 0
  have hqji (i : d) : q (j i) = p i := by simp [q, hj.eq_iff]
  have hqzero (k : w) (hk : k ∉ Set.range j) : q k = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact ite_eq_right (fun h => hk ⟨i, h⟩)
  have horth (k : w) (hk : k ∉ Set.range j) (i : d) : inner ℂ (b k) (u i) = 0 := by
    rw [← hbji i]
    exact b.orthonormal.inner_eq_zero (fun h => hk ⟨i, h.symm⟩)
  refine ⟨w, b, j, q, hj, hbji, ⟨?_, ?_⟩, hqji, hqzero, ?_⟩
  · intro k
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> first | exact hp i | exact le_rfl
  · intro k
    by_cases hk : k ∈ Set.range j
    · obtain ⟨i, rfl⟩ := hk
      rw [hqji, hbji]
      simp [finiteSpectrumOperator, InnerProductSpace.rankOne_apply,
        orthonormal_iff_ite.mp hu, eq_comm]
    · rw [hqzero k hk]
      simp [finiteSpectrumOperator, InnerProductSpace.rankOne_apply,
        fun i => inner_eq_zero_symm.mpr (horth k hk i)]
  · intro k hk x hx
    have hspan : Submodule.span ℂ (Set.range u) ≤ (innerSL ℂ (b k)).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact horth k hk i
    exact hspan hx

/-- Finite orthonormal spectral families with a common span determine the extended value. -/
theorem relativeEntropy_finite_families {I J : Type*}
    (b : HilbertBasis I ℂ E) (p : I → ℝ) (c : HilbertBasis J ℂ E) (q : J → ℝ)
    (u v : d → E) (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (r s : d → ℝ) (hr : ∀ i, 0 ≤ r i) (hs : ∀ j, 0 ≤ s j)
    (hspan : Submodule.span ℂ (Set.range u) = Submodule.span ℂ (Set.range v))
    (hT : (finiteSpectrumOperator u r).IsSymmetric)
    (hS : (finiteSpectrumOperator v s).IsSymmetric)
    (hp : Spectral b (finiteSpectrumOperator u r) p)
    (hq : Spectral c (finiteSpectrumOperator v s) q) :
    relativeEntropy b p c q = ∑ i, ∑ j,
      ENNReal.ofReal (‖inner ℂ (v j) (u i)‖ ^ 2) * scalarRelative (r i) (s j) := by
  classical
  obtain ⟨w, b', j, p', hj, hb', hp', hpj, hpzero, hborth⟩ := finite_eigenfamily_extension u hu r hr
  obtain ⟨z, c', k, q', hk, hc', hq', hqk, hqzero, hcorth⟩ := finite_eigenfamily_extension v hv s hs
  rw [relativeEntropy_basis_independent hT hS b p hp b' p' hp' c q hq c' q' hq']
  let f : w × z → ℝ≥0∞ := fun ij => ENNReal.ofReal (‖inner ℂ (c' ij.2) (b' ij.1)‖ ^ 2) *
    scalarRelative (p' ij.1) (q' ij.2)
  have hsupport : Function.support f ⊆ Set.range (fun ij : d × d => (j ij.1, k ij.2)) := by
    rintro ⟨a, e⟩ hne
    by_cases ha : a ∈ Set.range j
    · obtain ⟨i, rfl⟩ := ha
      by_cases he : e ∈ Set.range k
      · obtain ⟨l, rfl⟩ := he
        exact ⟨(i,l), rfl⟩
      · have hinner : inner ℂ (c' e) (b' (j i)) = 0 := by
          rw [hb']
          exact hcorth e he _ (hspan ▸ Submodule.subset_span ⟨i, rfl⟩)
        exact False.elim (hne (by simp [f, hinner]))
    · by_cases he : e ∈ Set.range k
      · obtain ⟨l, rfl⟩ := he
        have hinner : inner ℂ (c' (k l)) (b' a) = 0 := by
          rw [hc']
          apply inner_eq_zero_symm.mpr
          exact hborth a ha _ (hspan.symm ▸ Submodule.subset_span ⟨l, rfl⟩)
        exact False.elim (hne (by simp [f, hinner]))
      · exact False.elim (hne (by simp [f, hpzero a ha, hqzero e he, scalarRelative_self]))
  have hinj : Function.Injective (fun ij : d × d => (j ij.1, k ij.2)) := by
    intro x y h
    exact Prod.ext (hj (congrArg Prod.fst h)) (hk (congrArg Prod.snd h))
  change (∑' ij, f ij) = _
  rw [← hinj.tsum_eq hsupport, tsum_fintype, Fintype.sum_prod_type]
  simp only [f, hb', hc', hpj, hqk]

end

end SFLean.Full.W.ENW016
