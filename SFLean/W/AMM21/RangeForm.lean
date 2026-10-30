module

public import SFLean.W.AMM21.SingularSystem
public import SFLean.W.SDX016.Stability

@[expose] public section

noncomputable section
open Set
open scoped BigOperators Topology

namespace SFLean.Full.W.AMM21
open SFLean.Full.Thermal.Sandwich

variable {E H I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def singularHamiltonian (b : HilbertBasis I ℂ H) (s : I → ℝ) : Hamiltonian H I :=
  ⟨b, fun i => (s i ^ 2)⁻¹⟩

omit [CompleteSpace E] [CompleteSpace H] in
theorem singular_coefficient (b : HilbertBasis I ℂ H) (c : HilbertBasis I ℂ E)
    (T : E →L[ℂ] H) (s : I → ℝ) (hT : ∀ i, T (c i) = (s i : ℂ) • b i)
    (u : E) (i : I) : inner ℂ (b i) (T u) = (s i : ℂ) * inner ℂ (c i) u := by
  classical
  have hh := (T.hasSum (c.hasSum_repr u)).mapL (innerSL ℂ (b i))
  have he : (fun j => (innerSL ℂ (b i)) (T (c.repr u j • c j))) =
      fun j => if j = i then (s i : ℂ) * inner ℂ (c i) u else 0 := by
    ext j
    by_cases hji : j = i
    · subst j
      simp only [innerSL_apply_apply, map_smul, hT,
        inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one,
        HilbertBasis.repr_apply_apply, ite_true,
        smul_eq_mul]
      norm_num
      ring
    · simp only [innerSL_apply_apply, map_smul, hT,
        b.orthonormal.inner_eq_zero (Ne.symm hji), ite_eq_right hji, smul_zero]
  rw [he] at hh
  exact hh.unique (hasSum_ite_eq i _)

omit [CompleteSpace E] in
theorem singular_domain (b : HilbertBasis I ℂ H) (c : HilbertBasis I ℂ E)
    (T : E →L[ℂ] H) (s : I → ℝ) (hs : ∀ i, 0 < s i)
    (hT : ∀ i, T (c i) = (s i : ℂ) • b i) :
    formDomain (singularHamiltonian b s) = range T := by
  have hc := singular_coefficient b c T s hT
  ext f
  constructor
  · intro hf
    let z : I → ℂ := fun i => (s i : ℂ)⁻¹ * inner ℂ (b i) f
    have hz : Summable (fun i => ‖z i‖ ^ 2) := by
      change Summable (fun i => |(s i ^ 2)⁻¹| * ‖inner ℂ (b i) f‖ ^ 2) at hf
      simpa only [z, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, inv_pow, sq_abs, abs_inv, abs_sq] using hf
    let z' : lp (fun _ : I => ℂ) 2 := ⟨z, by
      apply memℓp_gen
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hz⟩
    let u := c.repr.symm z'
    refine ⟨u, ?_⟩
    apply b.repr.injective
    ext i
    simp only [HilbertBasis.repr_apply_apply]
    rw [hc]
    have hh : inner ℂ (c i) u = z i := by
      rw [← c.repr_apply_apply]
      change c.repr (c.repr.symm z') i = z i
      rw [c.repr.apply_symm_apply]
    rw [hh]
    dsimp only [z]
    rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast (hs i).ne'), one_mul]
  · rintro ⟨u, rfl⟩
    change Summable (fun i => |(s i ^ 2)⁻¹| * ‖inner ℂ (b i) (T u)‖ ^ 2)
    convert (SDX016.coefficients_hasSum c u).summable using 1
    ext i
    rw [hc]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      sq_abs, abs_inv, abs_sq]
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (hs i).ne'), one_mul]

omit [CompleteSpace E] in
theorem singular_pair (b : HilbertBasis I ℂ H) (c : HilbertBasis I ℂ E)
    (T : E →L[ℂ] H) (s : I → ℝ) (hs : ∀ i, 0 < s i)
    (hT : ∀ i, T (c i) = (s i : ℂ) • b i) (u v : E) :
    formPair (singularHamiltonian b s) (T u) (T v) = inner ℂ u v := by
  calc
    _ = ∑' i, star (inner ℂ (c i) u) * inner ℂ (c i) v := by
      apply tsum_congr
      intro i
      dsimp only [singularHamiltonian]
      rw [singular_coefficient b c T s hT, singular_coefficient b c T s hT]
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
      push_cast
      have hn : (s i : ℂ) ≠ 0 := by exact_mod_cast (hs i).ne'
      field_simp
    _ = inner ℂ u v := by
      simpa only [Complex.star_def, inner_conj_symm] using
        (c.hasSum_inner_mul_inner u v).tsum_eq

theorem compact_form_resolution (a : HilbertBasis I ℂ H)
    (T : E →L[ℂ] H) (hc : IsCompactOperator T)
    (hi : Function.Injective T) (hd : DenseRange T) :
    ∃ L : Hamiltonian H I, formDomain L = range T ∧
      ∀ u v : E, formPair L (T u) (T v) = inner ℂ u v := by
  obtain ⟨b, c, s, hs, he⟩ := compact_singular_system a T hc hi hd
  exact ⟨singularHamiltonian b s, singular_domain b c T s hs he,
    singular_pair b c T s hs he⟩

end SFLean.Full.W.AMM21
