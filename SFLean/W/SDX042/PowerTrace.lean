module

public import SFLean.Full.Thermal.Sandwich.Trace
public import SFLean.Full.Entropy.Vendor.TraceSpectral
public import Mathlib.SetTheory.Cardinal.Arithmetic

@[expose] public section

noncomputable section

open scoped BigOperators Topology

namespace SFLean.Full.W.SDX042

open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Entropy.Vendor.QuantumTrace

universe u v w

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {I : Type v} {J : Type w}

/-- A nonnegative functional power acts on each eigenvector by the scalar power. -/
theorem rpow_apply_eigenvector {T : H →L[ℂ] H} (hT : T.IsPositive)
    {x : H} {r : ℝ} (he : T x = (r : ℂ) • x) {p : ℝ} (hp : 0 ≤ p) :
    CFC.rpow T p x = ((r ^ p : ℝ) : ℂ) • x := by
  rw [show CFC.rpow T p = cfc (fun t : ℝ => t ^ p) T from
    CFC.rpow_eq_cfc_real (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT),
    cfc_real_eq_complex _ hT.isSelfAdjoint]
  have hf : Continuous (fun z : ℂ => ((z.re ^ p : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((Real.continuous_rpow_const hp).comp Complex.continuous_re)
  simpa using cfc_apply_eigenvector hT.isSymmetric he _ hf.continuousOn

omit [CompleteSpace H] in
/-- Each vector in one complete basis has a nonzero coefficient in the other. -/
theorem basis_support_cover (a : HilbertBasis I ℂ H) (b : HilbertBasis J ℂ H) :
    (⋃ i, Function.support (fun j => ‖inner ℂ (b j) (a i)‖ ^ 2)) = Set.univ := by
  classical
  apply Set.eq_univ_of_forall
  intro j
  by_contra hj
  have hz (i : I) : inner ℂ (a i) (b j) = 0 := by
    have hn : ‖inner ℂ (b j) (a i)‖ ^ 2 = 0 := by
      by_contra hn
      exact hj (Set.mem_iUnion.mpr ⟨i, hn⟩)
    have hi : inner ℂ (b j) (a i) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
    rw [← inner_conj_symm (a i) (b j), hi, map_zero]
  have hb : b j = 0 := by
    have hh := (a.hasSum_repr (b j)).tsum_eq.symm
    simpa only [a.repr_apply_apply, hz, zero_smul, tsum_zero] using hh
  exact b.orthonormal.ne_zero j hb

omit [CompleteSpace H] in
/-- For an infinite complete basis, countable coefficient supports bound any other index. -/
theorem basis_index_card_le [Infinite I] (a : HilbertBasis I ℂ H)
    (b : HilbertBasis J ℂ H) :
    Cardinal.lift.{v} (Cardinal.mk J) ≤ Cardinal.lift.{w} (Cardinal.mk I) := by
  let s (i : I) := Function.support (fun j => ‖inner ℂ (b j) (a i)‖ ^ 2)
  have hs (i : I) : Cardinal.mk (s i) ≤ Cardinal.aleph0 :=
    Cardinal.le_aleph0_iff_set_countable.mpr
      (basis_hasSum_norm_sq b (a i)).summable.countable_support
  calc
    Cardinal.lift.{v} (Cardinal.mk J) = Cardinal.lift.{v} (Cardinal.mk (⋃ i, s i)) := by
      rw [show (⋃ i, s i) = Set.univ from basis_support_cover a b, Cardinal.mk_univ]
    _ ≤ Cardinal.lift.{w} (Cardinal.mk I) * ⨆ i, Cardinal.lift.{v} (Cardinal.mk (s i)) :=
      Cardinal.mk_iUnion_le_lift s
    _ ≤ Cardinal.lift.{w} (Cardinal.mk I) * Cardinal.aleph0 := by
      apply mul_le_mul_right
      apply ciSup_le'
      intro i
      simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.mpr (hs i)
    _ = Cardinal.lift.{w} (Cardinal.mk I) :=
      Cardinal.mul_aleph0_eq (Cardinal.aleph0_le_lift.mpr (Cardinal.aleph0_le_mk I))

omit [CompleteSpace H] in
/-- Complete Hilbert bases of the same space have equivalent index types. -/
theorem hilbertBasis_index_equiv (a : HilbertBasis I ℂ H) (b : HilbertBasis J ℂ H) :
    Nonempty (I ≃ J) := by
  classical
  cases finite_or_infinite I with
  | inl hI =>
    let : Fintype I := Fintype.ofFinite I
    let : FiniteDimensional ℂ H := Module.Finite.of_basis a.toOrthonormalBasis.toBasis
    let : Finite J := b.orthonormal.linearIndependent.finite
    let : Fintype J := Fintype.ofFinite J
    exact ⟨a.toOrthonormalBasis.toBasis.indexEquiv b.toOrthonormalBasis.toBasis⟩
  | inr hI =>
    have hJ : Infinite J := by
      by_contra h
      let : Finite J := not_infinite_iff_finite.mp h
      let : Fintype J := Fintype.ofFinite J
      let : FiniteDimensional ℂ H := Module.Finite.of_basis b.toOrthonormalBasis.toBasis
      exact Module.Finite.not_linearIndependent_of_infinite a a.orthonormal.linearIndependent
    exact Cardinal.lift_mk_eq'.mp (le_antisymm (basis_index_card_le b a) (basis_index_card_le a b))

/-- Reindex a complete Hilbert basis along an equivalence. -/
theorem hilbertBasis_reindex (b : HilbertBasis J ℂ H) (e : I ≃ J) :
    ∃ c : HilbertBasis I ℂ H, ∀ i, c i = b (e i) := by
  have ho : Orthonormal ℂ (b ∘ e) := b.orthonormal.comp e e.injective
  have hr : Set.range (b ∘ e) = Set.range b := e.surjective.range_comp b
  refine ⟨HilbertBasis.mk ho ?_, ?_⟩
  · rw [hr, b.dense_span]
  · intro i
    simp only [HilbertBasis.coe_mk, Function.comp_apply]

/-- A finite positive power trace gives a complete eigenbasis and its scalar power sum. -/
theorem PowerTraceSpectrumStatement_holds (a : HilbertBasis I ℂ H) :
    SFLean.Full.Thermal.Sandwich.PowerTraceSpectrumStatement a := by
  intro T p hT hp hfinite
  have hTp : (CFC.rpow T p).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp CFC.rpow_nonneg
  obtain ⟨_J, c, u, hu, hsum, heig⟩ := exists_positive_eigenbasis a hTp hfinite.hasSum
  obtain ⟨e⟩ := hilbertBasis_index_equiv a c
  obtain ⟨b, hb⟩ := hilbertBasis_reindex c e
  have hroot : CFC.rpow (CFC.rpow T p) (1 / p) = T := by
    change (T ^ p) ^ (1 / p) = T
    rw [CFC.rpow_rpow_of_exponent_nonneg T p (1 / p) hp.le (one_div_pos.mpr hp).le
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT), mul_one_div_cancel hp.ne',
      CFC.rpow_one T (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT)]
  refine ⟨b, fun i => u (e i) ^ (1 / p), ⟨fun i => Real.rpow_nonneg (hu _) _, ?_⟩, ?_⟩
  · intro i
    rw [hb, ← hroot]
    exact rpow_apply_eigenvector hTp (heig (e i)) (one_div_pos.mpr hp).le
  · have hsum' : HasSum (fun i => u (e i)) (powerTrace a T p) :=
      e.hasSum_iff.mpr hsum
    convert hsum' using 1
    funext i
    rw [← Real.rpow_mul (hu _), one_div_mul_cancel hp.ne', Real.rpow_one]

end SFLean.Full.W.SDX042
