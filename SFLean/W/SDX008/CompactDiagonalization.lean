module

public import SFLean.Full.Thermal.Sandwich.Compression
public import SFLean.Full.Entropy.Vendor.CompactSpectral
public import Mathlib.SetTheory.Cardinal.Arithmetic

@[expose] public section

noncomputable section

namespace SFLean.Full.W.SDX008

open SFLean.Full.Thermal.Sandwich
open scoped Topology ComplexOrder

variable {H I J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open SFLean.Full.Entropy.Vendor.QuantumTrace

/-- Countable coefficient supports encode one complete basis in the other. -/
theorem basis_index_embedding_prod (a : HilbertBasis I ℂ H) (b : HilbertBasis J ℂ H) :
    Nonempty (J ↪ I × ℕ) := by
  classical
  let S (i : I) := Function.support (fun j => ‖inner ℂ (b j) (a i)‖ ^ 2)
  have hc (i : I) : (S i).Countable :=
    (basis_hasSum_norm_sq b (a i)).summable.countable_support
  have he (j : J) : ∃ i, j ∈ S i := by
    by_contra hn
    have hz (i : I) : inner ℂ (a i) (b j) = 0 := by
      have hzero : ‖inner ℂ (b j) (a i)‖ ^ 2 = 0 := by
        by_contra hzero
        exact hn ⟨i, hzero⟩
      apply norm_eq_zero.mp
      rw [norm_inner_symm]
      exact sq_eq_zero_iff.mp hzero
    have hzero : b j = 0 := by
      simpa only [a.repr_apply_apply, hz, zero_smul, tsum_zero] using
        (a.hasSum_repr (b j)).tsum_eq.symm
    exact b.orthonormal.ne_zero j hzero
  choose f hf using he
  let g : J → Σ i, S i := fun j => ⟨f j, ⟨j, hf j⟩⟩
  have hg : Function.Injective g := by
    intro j k h
    exact congrArg (fun z : Σ i, S i => (z.2 : J)) h
  let enc (i : I) : S i ↪ ℕ :=
    ⟨@Encodable.encode _ (hc i).toEncodable, @Encodable.encode_injective _ (hc i).toEncodable⟩
  let e : (Σ i, S i) ↪ I × ℕ :=
    ⟨fun z => (z.1, enc z.1 z.2), by
      intro ⟨i, j⟩ ⟨k, l⟩ h
      have hi : i = k := congrArg Prod.fst h
      subst k
      have hh : enc i j = enc i l := congrArg Prod.snd h
      exact congrArg (Sigma.mk i) ((enc i).injective hh)⟩
  exact ⟨(⟨g, hg⟩ : J ↪ Σ i, S i).trans e⟩

/-- An infinite basis absorbs the countable coefficient support of a second basis. -/
theorem basis_index_embedding [Infinite I]
    (a : HilbertBasis I ℂ H) (b : HilbertBasis J ℂ H) : Nonempty (J ↪ I) := by
  obtain ⟨f⟩ := basis_index_embedding_prod a b
  have hp : Nonempty (I × ℕ ≃ I) := Cardinal.eq.mp (by
    simp [Cardinal.mk_prod])
  obtain ⟨e⟩ := hp
  exact ⟨f.trans e.toEmbedding⟩

/-- Complete Hilbert bases of the same space have equivalent index types. -/
theorem basis_index_equiv (a : HilbertBasis I ℂ H) (b : HilbertBasis J ℂ H) :
    Nonempty (I ≃ J) := by
  classical
  cases finite_or_infinite I with
  | inl hI =>
    let : Finite I := hI
    let : Fintype I := Fintype.ofFinite I
    let : FiniteDimensional ℂ H := Module.Finite.of_basis a.toOrthonormalBasis.toBasis
    let : Finite J := b.orthonormal.linearIndependent.finite
    let : Fintype J := Fintype.ofFinite J
    exact ⟨a.toOrthonormalBasis.toBasis.indexEquiv b.toOrthonormalBasis.toBasis⟩
  | inr hI =>
    let : Infinite I := hI
    have hJ : Infinite J := by
      by_contra hn
      let : Finite J := not_infinite_iff_finite.mp hn
      let : Fintype J := Fintype.ofFinite J
      let : FiniteDimensional ℂ H := Module.Finite.of_basis b.toOrthonormalBasis.toBasis
      let : Finite I := a.orthonormal.linearIndependent.finite
      exact not_finite I
    let : Infinite J := hJ
    obtain ⟨f⟩ := basis_index_embedding b a
    obtain ⟨g⟩ := basis_index_embedding a b
    exact f.antisymm g

/-- A change of index preserves the complete orthonormal family. -/
theorem basis_reindex [CompleteSpace H] (b : HilbertBasis J ℂ H) (e : I ≃ J) :
    ∃ c : HilbertBasis I ℂ H, ∀ i, c i = b (e i) := by
  have ho : Orthonormal ℂ (b ∘ e) := b.orthonormal.comp e e.injective
  have hr : Set.range (b ∘ e) = Set.range b := e.surjective.range_comp b
  refine ⟨HilbertBasis.mk ho ?_, ?_⟩
  · rw [hr, b.dense_span]
  · intro i
    simp only [HilbertBasis.coe_mk, Function.comp_apply]

/-- Compactness permits only finitely many basis eigenvalues above a positive threshold. -/
theorem compact_spectral_upper_finite (b : HilbertBasis I ℂ H) (T : H →L[ℂ] H)
    (x : I → ℝ) (he : ∀ i, T (b i) = (x i : ℂ) • b i)
    (hK : IsCompactOperator T) {r : ℝ} (hr : 0 < r) :
    {i | r ≤ x i}.Finite := by
  classical
  obtain ⟨K, hKc, hTK⟩ := hK.image_closedBall_subset_compact (f := T.toLinearMap) 1
  obtain ⟨c, _, hcf, hcover⟩ := hKc.finite_cover_balls (half_pos hr)
  have hmem (i : I) : T (b i) ∈ K := by
    apply hTK
    refine ⟨b i, ?_, rfl⟩
    simp [Metric.mem_closedBall, dist_zero_right, b.orthonormal.norm_eq_one]
  let S := {i | r ≤ x i}
  have hex (i : S) : ∃ z : c, dist (T (b i)) (z : H) < r / 2 := by
    have h := hcover (hmem i)
    rcases Set.mem_iUnion.mp h with ⟨z, hz⟩
    rcases Set.mem_iUnion.mp hz with ⟨hzc, hz⟩
    exact ⟨⟨z, hzc⟩, hz⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hne' : (i : I) ≠ (j : I) := fun h => hne (Subtype.ext h)
    have hi : inner ℂ (b i) (T (b i) - T (b j)) = (x i : ℂ) := by
      simp only [inner_sub_right, he, inner_smul_right,
        b.orthonormal.inner_eq_zero hne', mul_zero, sub_zero]
      rw [inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one]
      simp
    have hlo : r ≤ dist (T (b i)) (T (b j)) := by
      have hn := norm_inner_le_norm (𝕜 := ℂ) (b i) (T (b i) - T (b j))
      rw [hi, b.orthonormal.norm_eq_one, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (hr.le.trans i.property)] at hn
      exact i.property.trans (by simpa only [dist_eq_norm] using hn)
    have hhi : dist (T (b i)) (T (b j)) < r := by
      have hj := hf j
      rw [← hij] at hj
      calc
        dist (T (b i)) (T (b j)) ≤
            dist (T (b i)) (f i : H) + dist (T (b j)) (f i : H) :=
          dist_triangle_right _ _ _
        _ < r := by linarith [hf i]
    exact (not_lt_of_ge hlo) hhi
  let : Finite c := hcf.to_subtype
  let : Finite S := Finite.of_injective f hinj
  exact Set.toFinite S

/-- Positive compact operators have a full nonnegative spectrum on the supplied index type. -/
theorem CompactDiagonalizationStatement_holds [CompleteSpace H] (a : HilbertBasis I ℂ H) :
    SFLean.Full.Thermal.Sandwich.CompactDiagonalizationStatement a := by
  classical
  intro T hT hK
  obtain ⟨J, b, z, hz⟩ := exists_eigenbasis hK hT.isSymmetric
  have hinner (j : J) : inner ℂ (b j) (T (b j)) = z j := by
    rw [hz, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one]
    simp
  have hnonneg (j : J) : 0 ≤ z j := by
    rw [← hinner j]
    exact hT.inner_nonneg_right _
  have hreal (j : J) : ((z j).re : ℂ) = z j := by
    apply Complex.ext
    · rfl
    · exact (Complex.nonneg_iff.mp (hnonneg j)).2
  obtain ⟨e⟩ := basis_index_equiv a b
  obtain ⟨c, hc⟩ := basis_reindex b e
  let x : I → ℝ := fun i => (z (e i)).re
  have he (i : I) : T (c i) = (x i : ℂ) • c i := by
    rw [hc, hz]
    exact congrArg (fun w : ℂ => w • b (e i)) (hreal (e i)).symm
  refine ⟨c, x, ⟨?_, he⟩, ?_⟩
  · intro i
    exact (Complex.nonneg_iff.mp (hnonneg (e i))).1
  · intro r hr
    exact compact_spectral_upper_finite c T x he hK hr

end SFLean.Full.W.SDX008
