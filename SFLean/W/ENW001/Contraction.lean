module

public import SFLean.Full.Entropy.Approximation
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace SFLean.Full.W.ENW001

noncomputable section

open scoped BigOperators ComplexOrder
open SFLean.Full.Entropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem spectral_orthonormal {T : E →L[ℂ] E} {v : ℕ → E} {p : ℕ → ℝ}
    (h : SpectralResolution T v p) :
    Orthonormal ℂ (fun j : {j // p j ≠ 0} => v j) := by
  refine ⟨fun j => ?_, fun j k hjk => ?_⟩
  · simp [h.2.2.1 j, j.property]
  · exact h.2.2.2.1 j k (fun hh => hjk (Subtype.ext hh))

omit [CompleteSpace E] in
theorem spectral_sum_sq_le {T : E →L[ℂ] E} {v : ℕ → E} {p : ℕ → ℝ}
    (h : SpectralResolution T v p) (x : E) (s : Finset ℕ) :
    ∑ j ∈ s, ‖inner ℂ (v j) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  classical
  have hb := (spectral_orthonormal h).sum_inner_products_le x
    (s := s.subtype (fun j => p j ≠ 0))
  rw [Finset.sum_subtype_eq_sum_filter (fun j => ‖inner ℂ (v j) x‖ ^ 2)] at hb
  convert hb using 1
  symm
  apply Finset.sum_filter_of_ne
  intro j hj hn hz
  have hv : v j = 0 := norm_eq_zero.mp (by simpa [hz] using h.2.2.1 j)
  simp [hv] at hn

omit [CompleteSpace E] in
theorem spectral_quadratic_hasSum {T : E →L[ℂ] E} {v : ℕ → E} {p : ℕ → ℝ}
    (h : SpectralResolution T v p) (x : E) :
    HasSum (fun j => p j * ‖inner ℂ (v j) x‖ ^ 2) (inner ℂ x (T x)).re := by
  have hh := ((h.2.2.2.2 x).mapL (innerSL ℂ x)).mapL Complex.reCLM
  convert hh using 1
  · ext j
    simp only [Complex.reCLM_apply, innerSL_apply_apply, inner_smul_right]
    rw [← inner_conj_symm x (v j), mul_assoc, Complex.mul_conj]
    simp [Complex.normSq_eq_norm_sq, -Complex.ofReal_pow]
  · rfl

omit [CompleteSpace E] in
theorem spectral_quadratic_le {T : E →L[ℂ] E} {v : ℕ → E} {p : ℕ → ℝ}
    (h : SpectralResolution T v p) (i : ℕ) (x : E)
    (hx : ∀ j < i, inner ℂ (v j) x = 0) :
    (inner ℂ x (T x)).re ≤ p i * ‖x‖ ^ 2 := by
  apply le_of_tendsto (spectral_quadratic_hasSum h x)
  apply Filter.Eventually.of_forall
  intro s
  calc
    ∑ j ∈ s, p j * ‖inner ℂ (v j) x‖ ^ 2 ≤
        p i * ∑ j ∈ s, ‖inner ℂ (v j) x‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      by_cases hji : j < i
      · simp [hx j hji]
      · exact mul_le_mul_of_nonneg_right (h.1 (Nat.le_of_not_gt hji)) (sq_nonneg _)
    _ ≤ p i * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (spectral_sum_sq_le h x s) (h.2.1 i)

omit [CompleteSpace E] in
theorem spectral_eigenvector {T : E →L[ℂ] E} {v : ℕ → E} {p : ℕ → ℝ}
    (h : SpectralResolution T v p) (j : ℕ) : T (v j) = (p j : ℂ) • v j := by
  classical
  by_cases hz : p j = 0
  · have hv : v j = 0 := norm_eq_zero.mp (by simpa [hz] using h.2.2.1 j)
    simp [hv]
  have hd : inner ℂ (v j) (v j) = 1 := by
    simp [inner_self_eq_norm_sq_to_K, h.2.2.1 j, hz]
  apply (h.2.2.2.2 (v j)).unique
  convert hasSum_ite_eq j ((p j : ℂ) • v j) using 1
  ext k
  by_cases hk : k = j
  · subst k
    simp only [ite_true, hd, mul_one]
  · simp [hk, h.2.2.2.1 k j hk]

omit [CompleteSpace E] in
theorem orthonormal_sum_norm_sq {J : Type*} [Fintype J] {u : J → E}
    (hu : Orthonormal ℂ u) (c : J → ℂ) :
    ‖∑ j, c j • u j‖ ^ 2 = ∑ j, ‖c j‖ ^ 2 := by
  rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ]
  simp only [sum_inner, inner_smul_left, hu.inner_right_fintype c, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Complex.conj_mul', ← Complex.ofReal_pow]
  rfl

omit [CompleteSpace E] in
theorem orthonormal_quadratic_eq {J : Type*} [Fintype J] {u : J → E}
    (hu : Orthonormal ℂ u) (c : J → ℂ) (r : J → ℝ) (T : E →L[ℂ] E)
    (he : ∀ j, T (u j) = (r j : ℂ) • u j) :
    (inner ℂ (∑ j, c j • u j) (T (∑ j, c j • u j))).re =
      ∑ j, r j * ‖c j‖ ^ 2 := by
  have hT : T (∑ j, c j • u j) = ∑ j, (c j * (r j : ℂ)) • u j := by
    simp only [map_sum, map_smul, he, smul_smul]
  rw [hT, inner_sum]
  simp only [inner_smul_right, hu.inner_left_fintype c, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_comm (c j) (r j : ℂ), mul_assoc, Complex.mul_conj]
  simp [Complex.normSq_eq_norm_sq, -Complex.ofReal_pow]

omit [CompleteSpace E] in
theorem exists_trial_vector (n : ℕ) (u : Fin (n+1) → E) (hu : Orthonormal ℂ u)
    (v : Fin n → E) (A : E →L[ℂ] E) :
    ∃ c : Fin (n+1) → ℂ, (∑ k, c k • u k) ≠ 0 ∧
      ∀ j, inner ℂ (v j) (A (∑ k, c k • u k)) = 0 := by
  classical
  let L : (Fin (n+1) → ℂ) →ₗ[ℂ] E :=
    ∑ k, (LinearMap.proj k).smulRight (u k)
  let f : (Fin (n+1) → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    LinearMap.pi (fun j => (innerSL ℂ (v j)).toLinearMap.comp (A.toLinearMap.comp L))
  have hker : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨c, hc, hcz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hsum : (∑ k, c k • u k) ≠ 0 := by
    intro hz
    apply hcz
    funext k
    have hh := hu.inner_right_fintype c k
    simpa [hz] using hh.symm
  refine ⟨c, hsum, ?_⟩
  intro j
  have hh := congrFun (LinearMap.mem_ker.mp hc) j
  simpa [f, L, LinearMap.sum_apply, LinearMap.smulRight_apply] using hh

theorem ContractionSpectrumBoundStatement_holds :
    SFLean.Full.Entropy.ContractionSpectrumBoundStatement E := by
  classical
  intro T S v w p q hp hq hdom i
  obtain ⟨V, hV, horder⟩ := hdom
  by_contra hh
  have hi : p i < q i := lt_of_not_ge hh
  have hqi : 0 < q i := lt_of_le_of_lt (hp.2.1 i) hi
  have hw : Orthonormal ℂ (fun j : Fin (i+1) => w j) := by
    refine ⟨fun j => ?_, fun j k hjk => ?_⟩
    · have hj : 0 < q j := lt_of_lt_of_le hqi (hq.1 (Nat.le_of_lt_succ j.isLt))
      simp [hq.2.2.1 j, ne_of_gt hj]
    · exact hq.2.2.2.1 j k (fun he => hjk (Fin.ext he))
  obtain ⟨c, hx, hvan⟩ := exists_trial_vector i (fun j => w j) hw
    (fun j : Fin i => v j) V.adjoint
  let x : E := ∑ j : Fin (i+1), c j • w j
  have hxn : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hlower : q i * ‖x‖ ^ 2 ≤ (inner ℂ x (S x)).re := by
    dsimp only [x]
    rw [orthonormal_quadratic_eq hw c (fun j => q j) S
      (fun j => spectral_eigenvector hq j), orthonormal_sum_norm_sq hw c, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_right (hq.1 (Nat.le_of_lt_succ j.isLt)) (sq_nonneg _)
  have hord : (inner ℂ x (S x)).re ≤
      (inner ℂ (V.adjoint x) (T (V.adjoint x))).re := by
    have hh := (ContinuousLinearMap.le_def.mp horder).re_inner_nonneg_right x
    change 0 ≤ (inner ℂ x (V (T (V.adjoint x)) - S x)).re at hh
    rw [inner_sub_right, Complex.sub_re,
      ← ContinuousLinearMap.adjoint_inner_left V (T (V.adjoint x)) x] at hh
    exact sub_nonneg.mp hh
  have hupper := spectral_quadratic_le hp i (V.adjoint x)
    (fun j hj => hvan ⟨j, hj⟩)
  have hnorm : ‖V.adjoint x‖ ≤ ‖x‖ := by
    calc
      ‖V.adjoint x‖ ≤ ‖V.adjoint‖ * ‖x‖ := V.adjoint.le_opNorm x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right
        ((ContinuousLinearMap.adjoint.norm_map V).le.trans hV) (norm_nonneg _)
      _ = ‖x‖ := one_mul _
  have hupper' : (inner ℂ (V.adjoint x) (T (V.adjoint x))).re ≤ p i * ‖x‖ ^ 2 :=
    hupper.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (hp.2.1 i))
  have hfinal := hlower.trans (hord.trans hupper')
  exact (not_le_of_gt hi) (le_of_mul_le_mul_right hfinal hxn)

end
end SFLean.Full.W.ENW001
