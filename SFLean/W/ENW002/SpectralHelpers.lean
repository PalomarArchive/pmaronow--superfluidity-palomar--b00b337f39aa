module

public import SFLean.Full.Entropy.Approximation
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace SFLean.Full.W.ENW002

noncomputable section
open scoped BigOperators Topology
open SFLean.Full.Entropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem spectral_quadratic_hasSum {T : E →L[ℂ] E} {v : ℕ → E} {p : ℕ → ℝ}
    (h : SpectralResolution T v p) (x : E) :
    HasSum (fun j => p j * ‖inner ℂ (v j) x‖ ^ 2) (inner ℂ x (T x)).re := by
  have hh := ((h.2.2.2.2 x).mapL (innerSL ℂ x)).mapL Complex.reCLM
  convert hh using 1
  · funext j
    simp only [Complex.reCLM_apply, innerSL_apply_apply, inner_smul_right]
    rw [← inner_conj_symm x (v j), mul_assoc, Complex.mul_conj]
    simp [Complex.normSq_eq_norm_sq, -Complex.ofReal_pow]
  · rfl

theorem spectral_bessel {T : E →L[ℂ] E} {v : ℕ → E} {p : ℕ → ℝ}
    (h : SpectralResolution T v p) (x : E) (s : Finset ℕ) :
    ∑ j ∈ s, ‖inner ℂ (v j) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  classical
  let t := s.filter (fun j => p j ≠ 0)
  have ho : Orthonormal ℂ (fun j : t => v j) := by
    constructor
    · intro j
      rw [h.2.2.1, ite_eq_right_iff]
      intro hp
      exact False.elim ((Finset.mem_filter.mp j.property).2 hp)
    · intro j k hjk
      exact h.2.2.2.1 _ _ (fun he => hjk (Subtype.ext he))
  have hb := ho.sum_inner_products_le x (s := Finset.univ)
  have he : (∑ j : t, ‖inner ℂ (v j) x‖ ^ 2) = ∑ j ∈ s, ‖inner ℂ (v j) x‖ ^ 2 := by
    calc
      _ = ∑ j ∈ t, ‖inner ℂ (v j) x‖ ^ 2 := Finset.sum_coe_sort t _
      _ = _ := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j hj
        split_ifs with hp
        · rfl
        · have hv : v j = 0 := norm_eq_zero.mp (by simpa [not_ne_iff.mp hp] using h.2.2.1 j)
          simp [hv]
  simpa only [he] using hb

theorem spectral_quadratic_upper {T : E →L[ℂ] E} {v : ℕ → E} {p : ℕ → ℝ}
    (h : SpectralResolution T v p) (i : ℕ) (x : E)
    (hx : ∀ j < i, inner ℂ (v j) x = 0) :
    (inner ℂ x (T x)).re ≤ p i * ‖x‖ ^ 2 := by
  apply le_of_tendsto (spectral_quadratic_hasSum h x)
  apply Filter.Eventually.of_forall
  intro s
  calc
    _ ≤ ∑ j ∈ s, p i * ‖inner ℂ (v j) x‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases hji : j < i
      · simp [hx j hji]
      · exact mul_le_mul_of_nonneg_right (h.1 (Nat.le_of_not_gt hji)) (sq_nonneg _)
    _ = p i * ∑ j ∈ s, ‖inner ℂ (v j) x‖ ^ 2 := (Finset.mul_sum ..).symm
    _ ≤ p i * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left (spectral_bessel h x s) (h.2.1 i)

theorem norm_sq_orthonormal_sum {ι : Type*} [Fintype ι] (w : ι → E)
    (ho : Orthonormal ℂ w) (a : ι → ℂ) :
    ‖∑ j, a j • w j‖ ^ 2 = ∑ j, ‖a j‖ ^ 2 := by
  rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ, ho.inner_sum a a Finset.univ, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_comm, Complex.mul_conj]
  simp [Complex.normSq_eq_norm_sq, -Complex.ofReal_pow]

theorem spectral_initial_orthonormal {T : E →L[ℂ] E} {v : ℕ → E} {p : ℕ → ℝ}
    (h : SpectralResolution T v p) {i : ℕ} (hi : 0 < p i) :
    Orthonormal ℂ (fun j : Fin (i+1) => v j) := by
  constructor
  · intro j
    have hj : p j ≠ 0 := ne_of_gt (hi.trans_le (h.1 (Nat.le_of_lt_succ j.isLt)))
    simp only [h.2.2.1, hj, ite_false]
  · intro j k hjk
    exact h.2.2.2.1 _ _ (fun he => hjk (Fin.ext he))

theorem spectral_quadratic_lower {T : E →L[ℂ] E} {v : ℕ → E} {p : ℕ → ℝ}
    (h : SpectralResolution T v p) {i : ℕ} (hi : 0 < p i)
    (a : Fin (i+1) → ℂ) :
    p i * ‖∑ j, a j • v j‖ ^ 2 ≤
      (inner ℂ (∑ j, a j • v j) (T (∑ j, a j • v j))).re := by
  classical
  let x : E := ∑ j, a j • v j
  have ho := spectral_initial_orthonormal h hi
  have he (j : Fin (i+1)) : inner ℂ (v j) x = a j :=
    ho.inner_right_sum a (Finset.mem_univ j)
  calc
    _ = ∑ j : Fin (i+1), p i * ‖a j‖ ^ 2 := by
      rw [norm_sq_orthonormal_sum _ ho, Finset.mul_sum]
    _ ≤ ∑ j : Fin (i+1), p j * ‖inner ℂ (v j) x‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro j hj
      rw [he]
      exact mul_le_mul_of_nonneg_right (h.1 (Nat.le_of_lt_succ j.isLt)) (sq_nonneg _)
    _ = ∑ j ∈ Finset.range (i+1), p j * ‖inner ℂ (v j) x‖ ^ 2 :=
      Fin.sum_univ_eq_sum_range (fun j => p j * ‖inner ℂ (v j) x‖ ^ 2) (i+1)
    _ ≤ (inner ℂ x (T x)).re :=
      sum_le_hasSum _ (fun j _ => mul_nonneg (h.2.1 j) (sq_nonneg _))
        (spectral_quadratic_hasSum h x)

theorem exists_initial_orthogonal (i : ℕ) (v : ℕ → E) (w : Fin (i+1) → E)
    (ho : Orthonormal ℂ w) :
    ∃ a : Fin (i+1) → ℂ, (∑ j, a j • w j) ≠ 0 ∧
      ∀ j < i, inner ℂ (v j) (∑ k, a k • w k) = 0 := by
  classical
  let f : (Fin (i+1) → ℂ) →ₗ[ℂ] (Fin i → ℂ) :=
    (LinearMap.pi (fun j : Fin i => (innerSL ℂ (v j)).toLinearMap)).comp
      (Fintype.linearCombination ℂ w)
  have hker : LinearMap.ker f ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨a, ha, hane⟩ := (LinearMap.ker f).ne_bot_iff.mp hker
  refine ⟨a, ?_, ?_⟩
  · intro hx
    apply hane
    funext j
    have hc := congrArg (inner ℂ (w j)) hx
    simpa only [ho.inner_right_sum a (Finset.mem_univ j), inner_zero_right,
      Pi.zero_apply] using hc
  · intro j hj
    have hc := congrFun (LinearMap.mem_ker.mp ha) ⟨j,hj⟩
    change inner ℂ (v j) (∑ k, a k • w k) = 0 at hc
    exact hc

theorem quadratic_le_opNorm (A : E →L[ℂ] E) (x : E) :
    (inner ℂ x (A x)).re ≤ ‖A‖ * ‖x‖ ^ 2 := by
  calc
    _ ≤ ‖inner ℂ x (A x)‖ := Complex.re_le_norm _
    _ ≤ ‖x‖ * ‖A x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖A‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg x)
    _ = _ := by ring

theorem spectral_le_add_norm {T S : E →L[ℂ] E} {v w : ℕ → E} {p q : ℕ → ℝ}
    (hp : SpectralResolution T v p) (hq : SpectralResolution S w q) (i : ℕ) :
    q i ≤ p i + ‖S-T‖ := by
  by_cases hi : 0 < q i
  · obtain ⟨a, hne, horth⟩ := exists_initial_orthogonal i v
      (fun j : Fin (i+1) => w j) (spectral_initial_orthonormal hq hi)
    let x : E := ∑ j : Fin (i+1), a j • w j
    have hx : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hlow := spectral_quadratic_lower hq hi a
    have hupp := spectral_quadratic_upper hp i x horth
    have hdiff := quadratic_le_opNorm (S-T) x
    have he : (inner ℂ x ((S-T) x)).re =
        (inner ℂ x (S x)).re - (inner ℂ x (T x)).re := by
      simp only [sub_apply, inner_sub_right, Complex.sub_re]
    rw [he] at hdiff
    apply (mul_le_mul_iff_left₀ hx).mp
    change q i * ‖x‖ ^ 2 ≤ (inner ℂ x (S x)).re at hlow
    nlinarith
  · exact (le_of_not_gt hi).trans (add_nonneg (hp.2.1 i) (norm_nonneg _))

end
end SFLean.Full.W.ENW002
