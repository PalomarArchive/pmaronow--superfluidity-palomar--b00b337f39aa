module

public import SFLean.Full.Entropy.Holder
public import SFLean.Full.Entropy.Vendor.TraceSpectral

@[expose] public section

namespace SFLean.Full.W.ENW007

noncomputable section

open SFLean.Full.Entropy
open SFLean.Full.Entropy.Vendor.QuantumTrace
open scoped BigOperators Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Positive functional powers preserve eigenvectors, including the zero eigenspace. -/
theorem rpow_apply_eigenvector {T : E →L[ℂ] E} (hT : T.IsPositive)
    {x : E} {r : ℝ} (he : T x = (r : ℂ) • x) {p : ℝ} (hp : 0 ≤ p) :
    CFC.rpow T p x = (r ^ p : ℝ) • x := by
  rw [show CFC.rpow T p = cfc (fun t : ℝ => t ^ p) T from
    CFC.rpow_eq_cfc_real (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT),
    cfc_real_eq_complex _ hT.isSelfAdjoint]
  have hf : Continuous (fun z : ℂ => ((z.re ^ p : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((Real.continuous_rpow_const hp).comp Complex.continuous_re)
  simpa using cfc_apply_eigenvector hT.isSymmetric he _ hf.continuousOn

omit [CompleteSpace E] in
/-- A supplied countable Hilbert basis makes the index of every Hilbert basis countable. -/
theorem hilbertBasis_index_countable (a : HilbertBasis ℕ ℂ E)
    {J : Type*} (b : HilbertBasis J ℂ E) : Countable J := by
  classical
  have hc (n : ℕ) : Set.Countable
      (Function.support (fun j => ‖inner ℂ (b j) (a n)‖ ^ 2)) :=
    (basis_hasSum_norm_sq b (a n)).summable.countable_support
  have hcover : (Set.univ : Set J) ⊆
      ⋃ n, Function.support (fun j => ‖inner ℂ (b j) (a n)‖ ^ 2) := by
    intro j _
    by_contra hj
    have hz (n : ℕ) : inner ℂ (a n) (b j) = 0 := by
      have hn : ‖inner ℂ (b j) (a n)‖ ^ 2 = 0 := by
        by_contra hn
        exact hj (Set.mem_iUnion.mpr ⟨n, hn⟩)
      have hi : inner ℂ (b j) (a n) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
      rw [← inner_conj_symm (a n) (b j), hi, map_zero]
    have hb : b j = 0 := by
      have hh := (a.hasSum_repr (b j)).tsum_eq.symm
      simpa only [a.repr_apply_apply, hz, zero_smul, tsum_zero] using hh
    exact b.orthonormal.ne_zero j hb
  exact Set.countable_univ_iff.mp ((Set.countable_iUnion hc).mono hcover)

omit [CompleteSpace E] in
/-- A complete basis indexed by natural numbers forces every complete basis to be infinite. -/
theorem hilbertBasis_index_infinite (a : HilbertBasis ℕ ℂ E)
    {J : Type*} (b : HilbertBasis J ℂ E) : Infinite J := by
  classical
  by_contra hf
  let : Finite J := not_infinite_iff_finite.mp hf
  let : Fintype J := Fintype.ofFinite J
  let : FiniteDimensional ℂ E := Module.Finite.of_basis b.toOrthonormalBasis.toBasis
  exact Module.Finite.not_linearIndependent_of_infinite a a.orthonormal.linearIndependent

/-- Reindexing a complete Hilbert basis preserves its vectors and completeness. -/
theorem hilbertBasis_reindex_nat {J : Type*} (b : HilbertBasis J ℂ E) (e : ℕ ≃ J) :
    ∃ c : HilbertBasis ℕ ℂ E, ∀ n, c n = b (e n) := by
  have ho : Orthonormal ℂ (b ∘ e) := b.orthonormal.comp e e.injective
  have hr : Set.range (b ∘ e) = Set.range b := e.surjective.range_comp b
  refine ⟨HilbertBasis.mk ho ?_, ?_⟩
  · rw [hr, b.dense_span]
  · intro n
    simp only [HilbertBasis.coe_mk, Function.comp_apply]

/-- A finite positive power trace gives a complete eigenbasis and its power sum. -/
theorem PowerTraceSpectrumStatement_holds (a : HilbertBasis ℕ ℂ E) :
    SFLean.Full.Entropy.PowerTraceSpectrumStatement a := by
  intro T p hT hp hfinite
  have hTp : (CFC.rpow T p).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp CFC.rpow_nonneg
  obtain ⟨J, c, u, hu, hsum, heig⟩ := exists_positive_eigenbasis a hTp hfinite.hasSum
  let : Countable J := hilbertBasis_index_countable a c
  let : Infinite J := hilbertBasis_index_infinite a c
  let : Encodable J := Encodable.ofCountable J
  let : Denumerable J := Denumerable.ofEncodableOfInfinite J
  let e : ℕ ≃ J := (Denumerable.eqv J).symm
  obtain ⟨b, hb⟩ := hilbertBasis_reindex_nat c e
  have hroot : CFC.rpow (CFC.rpow T p) (1 / p) = T := by
    change (T ^ p) ^ (1 / p) = T
    rw [CFC.rpow_rpow_of_exponent_nonneg T p (1 / p) hp.le (one_div_pos.mpr hp).le
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT), mul_one_div_cancel hp.ne',
      CFC.rpow_one T (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT)]
  refine ⟨b, fun n => u (e n) ^ (1 / p), ⟨fun n => Real.rpow_nonneg (hu _) _, ?_⟩, ?_⟩
  · intro n
    rw [hb, ← hroot]
    exact rpow_apply_eigenvector hTp (heig (e n)) (one_div_pos.mpr hp).le
  · have hsum' : HasSum (fun n => u (e n)) (trace a (CFC.rpow T p)) :=
      e.hasSum_iff.mpr hsum
    convert hsum' using 1
    funext n
    rw [← Real.rpow_mul (hu _), one_div_mul_cancel hp.ne', Real.rpow_one]

end

end SFLean.Full.W.ENW007
