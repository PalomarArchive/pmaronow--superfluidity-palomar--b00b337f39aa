module

public import SFLean.Full.Thermal.Sandwich.Compression
public import Mathlib.Analysis.InnerProductSpace.Orthonormal

@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped BigOperators ComplexConjugate

namespace SFLean.Full.W.SDX011

open SFLean.Full.Thermal.Sandwich

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T : E →L[ℂ] E} {v : ℕ → E} {x : ℕ → ℝ}

theorem resolution_vector_zero (h : Resolution T v x) {i : ℕ} (hi : x i = 0) :
    v i = 0 := by
  exact norm_eq_zero.mp (by simpa [hi] using h.2.2.1 i)

theorem resolution_eigenvector (h : Resolution T v x) (i : ℕ) :
    T (v i) = (x i : ℂ) • v i := by
  classical
  have hh : HasSum (fun j => ((x j : ℂ) * inner ℂ (v j) (v i)) • v j)
      ((x i : ℂ) • v i) := by
    convert hasSum_ite_eq i ((x i : ℂ) • v i) using 1
    funext j
    by_cases hji : j = i
    · subst j
      by_cases hx : x i = 0
      · simp [hx]
      · simp [inner_self_eq_norm_sq_to_K, h.2.2.1 i, hx]
    · simp [hji, h.2.2.2.1 j i hji]
  exact (h.2.2.2.2 (v i)).unique hh

theorem resolution_orthonormal (h : Resolution T v x) :
    Orthonormal ℂ (fun i : {i // x i ≠ 0} => v i) := by
  refine ⟨?_, ?_⟩
  · intro i
    simpa [i.property] using h.2.2.1 i
  · intro i j hij
    exact h.2.2.2.1 i j (fun he => hij (Subtype.ext he))

theorem resolution_bessel (h : Resolution T v x) (f : E) :
    Summable (fun i => ‖inner ℂ (v i) f‖ ^ 2) ∧
      (∑' i, ‖inner ℂ (v i) f‖ ^ 2) ≤ ‖f‖ ^ 2 := by
  let S : Set ℕ := {i | x i ≠ 0}
  have hs := (resolution_orthonormal h).inner_products_summable f
  have hsupp : Function.support (fun i => ‖inner ℂ (v i) f‖ ^ 2) ⊆ S := by
    intro i hi hxi
    exact hi (by simp [resolution_vector_zero h hxi])
  have hh := (hasSum_subtype_iff_of_support_subset hsupp).mp hs.hasSum
  refine ⟨hh.summable, ?_⟩
  rw [hh.tsum_eq]
  exact (resolution_orthonormal h).tsum_inner_products_le f

theorem spectral_coefficient_re (a : ℝ) (z : ℂ) :
    ((a : ℂ) * z * conj z).re = a * ‖z‖ ^ 2 := by
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul, Complex.ofReal_re]

theorem resolution_quadratic_hasSum (h : Resolution T v x) (f : E) :
    HasSum (fun i => x i * ‖inner ℂ (v i) f‖ ^ 2) (inner ℂ f (T f)).re := by
  have hh := Complex.reCLM.hasSum ((innerSL ℂ f).hasSum (h.2.2.2.2 f))
  simp only [innerSL_apply_apply, Complex.reCLM_apply, inner_smul_right] at hh
  convert hh using 1
  funext j
  rw [← inner_conj_symm f (v j), spectral_coefficient_re]

theorem resolution_tail_bound (h : Resolution T v x) (i : ℕ) (f : E)
    (hf : ∀ j < i, inner ℂ (v j) f = 0) :
    (inner ℂ f (T f)).re ≤ x i * ‖f‖ ^ 2 := by
  obtain ⟨hs, hb⟩ := resolution_bessel h f
  have hpoint : ∀ j, x j * ‖inner ℂ (v j) f‖ ^ 2 ≤
      x i * ‖inner ℂ (v j) f‖ ^ 2 := by
    intro j
    by_cases hj : j < i
    · simp [hf j hj]
    · exact mul_le_mul_of_nonneg_right (h.1 (Nat.le_of_not_gt hj)) (sq_nonneg _)
  exact (hasSum_le hpoint (resolution_quadratic_hasSum h f)
    (hs.hasSum.mul_left (x i))).trans (mul_le_mul_of_nonneg_left hb (h.2.1 i))

theorem resolution_head_orthonormal (h : Resolution T v x) {i : ℕ} (hi : 0 < x i) :
    Orthonormal ℂ (fun j : Fin (i + 1) => v j) := by
  refine ⟨?_, ?_⟩
  · intro j
    have hj : x j ≠ 0 := ne_of_gt (hi.trans_le (h.1 (Nat.le_of_lt_succ j.isLt)))
    simpa [hj] using h.2.2.1 j
  · intro j k hjk
    exact h.2.2.2.1 j k (fun he => hjk (Fin.ext he))

theorem orthonormal_norm_sum {J : Type*} [Fintype J] {u : J → E}
    (hu : Orthonormal ℂ u) (c : J → ℂ) :
    ‖∑ j, c j • u j‖ ^ 2 = ∑ j, ‖c j‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, hu.inner_sum c c Finset.univ]
  change (∑ j, conj (c j) * c j).re = _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

theorem resolution_head_bound (h : Resolution T v x) {i : ℕ} (hi : 0 < x i)
    (c : Fin (i + 1) → ℂ) :
    x i * ‖∑ j, c j • v j‖ ^ 2 ≤
      (inner ℂ (∑ j, c j • v j) (T (∑ j, c j • v j))).re := by
  have ho := resolution_head_orthonormal h hi
  have hq : (inner ℂ (∑ j, c j • v j) (T (∑ j, c j • v j))).re =
      ∑ j : Fin (i + 1), x j * ‖c j‖ ^ 2 := by
    simp only [map_sum, map_smul, resolution_eigenvector h, smul_smul,
      inner_sum, inner_smul_right, ho.inner_left_fintype, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm (c j) (x j : ℂ), spectral_coefficient_re]
  rw [hq, orthonormal_norm_sum ho c, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_right (h.1 (Nat.le_of_lt_succ j.isLt)) (sq_nonneg _)

end SFLean.Full.W.SDX011
