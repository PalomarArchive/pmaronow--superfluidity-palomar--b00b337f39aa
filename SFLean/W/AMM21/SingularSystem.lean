module

public import SFLean.W.SDX008.CompactDiagonalization

@[expose] public section

noncomputable section
open Set
open scoped BigOperators Topology

namespace SFLean.Full.W.AMM21

variable {E H I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem adjoint_injective_of_dense (T : E →L[ℂ] H) (hd : DenseRange T) :
    Function.Injective T.adjoint := by
  apply (injective_iff_map_eq_zero T.adjoint).mpr
  intro f hf
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  have hh : ∀ x : E, inner ℂ (T x) f = 0 := by
    intro x
    rw [← T.adjoint_inner_right, hf, inner_zero_right]
  have hz : ∀ x : H, inner ℂ x f = 0 := by
    exact congrFun (hd.equalizer (continuous_id.inner continuous_const)
      continuous_const (funext hh))
  exact hz f

/-- A compact injection with dense range has complete singular systems in both spaces. -/
theorem compact_singular_system (a : HilbertBasis I ℂ H)
    (T : E →L[ℂ] H) (hc : IsCompactOperator T)
    (hi : Function.Injective T) (hd : DenseRange T) :
    ∃ (b : HilbertBasis I ℂ H) (c : HilbertBasis I ℂ E) (s : I → ℝ),
      (∀ i, 0 < s i) ∧ ∀ i, T (c i) = (s i : ℂ) • b i := by
  classical
  let R := T.comp T.adjoint
  have hRpos : R.IsPositive := ContinuousLinearMap.isPositive_self_comp_adjoint T
  have hRc : IsCompactOperator R := hc.comp_clm _
  have hRi : Function.Injective R :=
    T.self_comp_adjoint_injective_iff.mpr (adjoint_injective_of_dense T hd)
  obtain ⟨b, r, ⟨hr, he⟩, _⟩ :=
    SDX008.CompactDiagonalizationStatement_holds a R hRpos hRc
  have hrpos (i : I) : 0 < r i := by
    refine lt_of_le_of_ne (hr i) ?_
    intro hz
    have hh : R (b i) = R 0 := by rw [he i, ← hz]; simp
    exact b.orthonormal.ne_zero i (hRi hh)
  let s : I → ℝ := fun i => Real.sqrt (r i)
  have hs (i : I) : 0 < s i := Real.sqrt_pos.mpr (hrpos i)
  have hs2 (i : I) : s i * s i = r i := Real.mul_self_sqrt (hr i)
  let u : I → E := fun i => ((s i)⁻¹ : ℂ) • T.adjoint (b i)
  have hTu (i : I) : T (u i) = (s i : ℂ) • b i := by
    simp only [u, map_smul]
    change ((s i)⁻¹ : ℂ) • R (b i) = _
    rw [he i, smul_smul]
    congr 1
    norm_cast
    rw [← hs2 i, ← mul_assoc, inv_mul_cancel₀ (hs i).ne', one_mul]
  have hon : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    intro i j
    have hbase : inner ℂ (T.adjoint (b i)) (T.adjoint (b j)) =
        (r j : ℂ) * inner ℂ (b i) (b j) := by
      rw [T.adjoint_inner_left]
      change inner ℂ (b i) (R (b j)) = _
      rw [he j, inner_smul_right]
    simp only [u, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal, hbase]
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one]
      rw [← hs2 i]
      push_cast
      have hn : (s i : ℂ) ≠ 0 := by exact_mod_cast (hs i).ne'
      field_simp
    · rw [ite_eq_right hij, b.orthonormal.inner_eq_zero hij]
      simp
  have hcomplete : (Submodule.span ℂ (range u))ᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have hu (i : I) : inner ℂ (u i) x = 0 :=
      (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span ⟨i, rfl⟩)
    have hTx (i : I) : inner ℂ (b i) (T x) = 0 := by
      have hh := hu i
      simp only [u, inner_smul_left, map_inv₀, Complex.conj_ofReal,
        T.adjoint_inner_left] at hh
      exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast inv_ne_zero (hs i).ne')
    have hzero : T x = 0 := by
      apply b.repr.injective
      ext i
      simpa only [HilbertBasis.repr_apply_apply, lp.coeFn_zero, Pi.zero_apply,
        inner_zero_right] using hTx i
    exact hi (by simpa using hzero)
  refine ⟨b, HilbertBasis.mkOfOrthogonalEqBot hon hcomplete, s, hs, ?_⟩
  simpa only [HilbertBasis.coe_mkOfOrthogonalEqBot] using hTu

end SFLean.Full.W.AMM21
