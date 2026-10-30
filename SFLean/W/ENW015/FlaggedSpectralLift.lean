module

public import SFLean.Full.Entropy.Mixture
public import SFLean.Full.Entropy.Vendor.TraceSpectral
public import Mathlib.Basic.Denumerable

@[expose] public section

namespace SFLean.Full.W.ENW015

noncomputable section

open SFLean.Full.Entropy
open scoped BigOperators ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def initialProjection (a : HilbertBasis ℕ ℂ E) (n : ℕ) : E →L[ℂ] E :=
  ∑ i : Fin n, InnerProductSpace.rankOne ℂ (a i.val) (a i.val)

theorem initialProjection_adjoint (a : HilbertBasis ℕ ℂ E) (n : ℕ) :
    (initialProjection a n).adjoint = initialProjection a n := by
  simp [initialProjection]

omit [CompleteSpace E] in
theorem initialProjection_apply_basis (a : HilbertBasis ℕ ℂ E) (n m : ℕ) :
    initialProjection a n (a m) = if m < n then a m else 0 := by
  classical
  simp only [initialProjection, sum_apply, InnerProductSpace.rankOne_apply,
    orthonormal_iff_ite.mp a.orthonormal, ite_smul, one_smul, zero_smul]
  split_ifs with hm
  · rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin n)]
    · simp only [↓reduceIte]
    · intro i _ hi
      exact ite_eq_right (fun he => hi (Fin.ext he))
    · simp
  · apply Finset.sum_eq_zero
    intro i _
    have hi : i.val ≠ m := by intro he; exact hm (he ▸ i.isLt)
    simp only [hi, ↓reduceIte]

omit [CompleteSpace E] in
theorem initialProjection_compression (a : HilbertBasis ℕ ℂ E)
    (T : E →L[ℂ] E) (n : ℕ) :
    initialProjection a n ∘L T ∘L initialProjection a n =
    ∑ i : Fin n, ∑ j : Fin n, (inner ℂ (a i.val) (T (a j.val))) •
      InnerProductSpace.rankOne ℂ (a i.val) (a j.val) := by
  ext x
  simp only [initialProjection, ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
    InnerProductSpace.rankOne_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]

omit [CompleteSpace E] in
theorem discarded_mass_nonneg (a : HilbertBasis ℕ ℂ E) (T : E →L[ℂ] E)
    (hT : Density a T) (n : ℕ) :
    0 ≤ 1 - ∑ i : Fin n, diagonal a T i.val := by
  apply sub_nonneg.mpr
  rw [Fin.sum_univ_eq_sum_range]
  exact sum_le_hasSum (Finset.range n) (fun i _ => hT.1.re_inner_nonneg_right (a i)) hT.2

theorem flagOperator_positive (a : HilbertBasis ℕ ℂ E) (T : E →L[ℂ] E)
    (hT : Density a T) (n : ℕ) : (flagOperator a T n).IsPositive := by
  have hc := hT.1.adjoint_conj (initialProjection a n)
  rw [initialProjection_adjoint, initialProjection_compression] at hc
  apply hc.add
  exact ContinuousLinearMap.nonneg_iff_isPositive.mp
    (smul_nonneg (discarded_mass_nonneg a T hT n)
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr
        (InnerProductSpace.isPositive_rankOne_self (a n))))

theorem flagOperator_diagonal (a : HilbertBasis ℕ ℂ E) (T : E →L[ℂ] E) (n m : ℕ) :
    diagonal a (flagOperator a T n) m =
      (if m < n then diagonal a T m else 0) +
      (if m = n then 1 - ∑ i : Fin n, diagonal a T i.val else 0) := by
  rw [diagonal, flagOperator, ← initialProjection_compression]
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply,
    inner_add_right, Complex.add_re]
  congr 1
  · rw [← ContinuousLinearMap.adjoint_inner_left, initialProjection_adjoint,
      initialProjection_apply_basis]
    split_ifs <;> simp [diagonal]
  · by_cases hm : m = n
    · subst m
      simp only [ite_true, InnerProductSpace.rankOne_apply,
        RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right,
        inner_self_eq_norm_sq_to_K, a.orthonormal.norm_eq_one]
      simp
    · simp [InnerProductSpace.rankOne_apply, orthonormal_iff_ite.mp a.orthonormal,
        hm, Ne.symm hm]

theorem flagOperator_hasSum_diagonal (a : HilbertBasis ℕ ℂ E)
    (T : E →L[ℂ] E) (n : ℕ) : HasSum (diagonal a (flagOperator a T n)) 1 := by
  classical
  have hs : HasSum (diagonal a (flagOperator a T n))
      (∑ k ∈ Finset.range (n + 1), diagonal a (flagOperator a T n) k) :=
    hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) (by
      intro k hk
      have hk : n + 1 ≤ k := Nat.le_of_not_gt (Finset.mem_range.not.mp hk)
      rw [flagOperator_diagonal]
      simp only [show ¬ k < n by omega, show k ≠ n by omega, ↓reduceIte, zero_add])
  have hbefore : (∑ k ∈ Finset.range n, diagonal a (flagOperator a T n) k) =
      ∑ k ∈ Finset.range n, diagonal a T k := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk := Finset.mem_range.mp hk
    rw [flagOperator_diagonal]
    simp only [hk, show k ≠ n by omega, ↓reduceIte, add_zero]
  convert hs using 1
  rw [Finset.sum_range_succ, hbefore, flagOperator_diagonal]
  simp only [lt_self_iff_false, ↓reduceIte, zero_add, Fin.sum_univ_eq_sum_range]
  ring

theorem flagOperator_density (a : HilbertBasis ℕ ℂ E) (T : E →L[ℂ] E)
    (hT : Density a T) (n : ℕ) : Density a (flagOperator a T n) :=
  ⟨flagOperator_positive a T hT n, flagOperator_hasSum_diagonal a T n⟩

omit [CompleteSpace E] in
theorem hilbertBasis_countable (a : HilbertBasis ℕ ℂ E) {J : Type*}
    (c : HilbertBasis J ℂ E) : Countable J := by
  classical
  have hs : ∀ n : ℕ,
      (Function.support (fun j => ‖inner ℂ (c j) (a n)‖ ^ 2)).Countable :=
    fun n => (Vendor.QuantumTrace.basis_hasSum_norm_sq c (a n)).summable.countable_support
  have hu : Set.univ ⊆ ⋃ n : ℕ, Function.support (fun j => ‖inner ℂ (c j) (a n)‖ ^ 2) := by
    intro j _
    have hj : ∃ n, inner ℂ (a n) (c j) ≠ 0 := by
      by_contra hn
      push Not at hn
      have he : a.repr (c j) = 0 := by
        ext n
        simpa [a.repr_apply_apply] using hn n
      exact c.orthonormal.ne_zero j (a.repr.injective (by simpa using he))
    obtain ⟨n, hn⟩ := hj
    apply Set.mem_iUnion.mpr
    refine ⟨n, ?_⟩
    simp only [Function.mem_support, ne_eq, pow_eq_zero_iff, OfNat.ofNat_ne_zero,
      not_false_eq_true, norm_eq_zero, norm_inner_symm (c j) (a n)]
    exact hn
  exact Set.countable_univ_iff.mp ((Set.countable_iUnion hs).mono hu)

omit [CompleteSpace E] in
theorem hilbertBasis_infinite (a : HilbertBasis ℕ ℂ E) {J : Type*}
    (c : HilbertBasis J ℂ E) : Infinite J := by
  classical
  apply not_finite_iff_infinite.mp
  intro hJ
  let := Fintype.ofFinite J
  let : FiniteDimensional ℂ E := c.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
  have : Finite ℕ := a.orthonormal.linearIndependent.finite
  exact not_finite ℕ

theorem exists_nat_spectral (a : HilbertBasis ℕ ℂ E) (T : E →L[ℂ] E)
    (hT : Density a T) : ∃ (b : HilbertBasis ℕ ℂ E) (p : ℕ → ℝ), Spectral b T p := by
  classical
  obtain ⟨J, c, p, hp, _, he⟩ := Vendor.QuantumTrace.exists_positive_eigenbasis a hT.1 hT.2
  have : Countable J := hilbertBasis_countable a c
  have : Infinite J := hilbertBasis_infinite a c
  obtain ⟨e⟩ := (inferInstance : Nonempty (ℕ ≃ J))
  have hd : ⊤ ≤ (Submodule.span ℂ (Set.range (c ∘ e))).topologicalClosure := by
    rw [e.surjective.range_comp, c.dense_span]
  let b : HilbertBasis ℕ ℂ E := HilbertBasis.mk (c.orthonormal.comp e e.injective) hd
  refine ⟨b, p ∘ e, fun i => hp (e i), ?_⟩
  intro i
  simpa only [b, HilbertBasis.coe_mk, Function.comp_apply] using he (e i)

theorem FlaggedSpectralLiftStatement_holds (a : HilbertBasis ℕ ℂ E) :
    SFLean.Full.Entropy.FlaggedSpectralLiftStatement a := by
  intro r hr n
  have hfirst := flagOperator_density a r.first hr.1 n
  have hsecond := flagOperator_density a r.second hr.2.1 n
  obtain ⟨b, p, hp⟩ := exists_nat_spectral a _ hfirst
  obtain ⟨c, q, hq⟩ := exists_nat_spectral a _ hsecond
  exact ⟨⟨flagOperator a r.first n, flagOperator a r.second n, b, c, p, q⟩,
    ⟨hfirst, hsecond, hp, hq⟩, rfl, rfl⟩

end

end SFLean.Full.W.ENW015
