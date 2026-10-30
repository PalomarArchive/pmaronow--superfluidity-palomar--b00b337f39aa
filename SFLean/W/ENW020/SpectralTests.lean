module

public import SFLean.W.ENW020.FiniteTrace

@[expose] public section

namespace SFLean.Full.W.ENW020
noncomputable section
open scoped BigOperators ComplexConjugate
open SFLean.Full.Entropy InnerProductSpace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def spectralTest (u v : HilbertBasis ℕ ℂ E) (s : Finset (ℕ × ℕ))
    (z : ℕ × ℕ → ℂ) : E →L[ℂ] E :=
  ∑ ij ∈ s, rankOne ℂ (z ij • u ij.1) (v ij.2)

theorem real_conj_mul (p : ℝ) (z : ℂ) :
    (conj z * ((p : ℂ) * z)).re = p * ‖z‖ ^ 2 := by
  have h : conj z * ((p : ℂ) * z) = (p : ℂ) * (conj z * z) := by ring
  rw [h, Complex.conj_mul']
  simp [← Complex.ofReal_pow]

theorem first_cross (u v : HilbertBasis ℕ ℂ E) (T : E →L[ℂ] E) (p : ℕ → ℝ)
    (hp : Spectral u T p) (z : ℕ × ℕ → ℂ) (ij kl : ℕ × ℕ) :
    (inner ℂ (v kl.2)
      ((inner ℂ (z ij • u ij.1) (T (z kl • u kl.1))) • v ij.2)).re =
      if ij = kl then p ij.1 * ‖z ij‖ ^ 2 else 0 := by
  by_cases h : ij = kl
  · subst kl
    simp only [map_smul, hp.2, inner_smul_left, inner_smul_right,
      orthonormal_iff_ite.mp u.orthonormal, orthonormal_iff_ite.mp v.orthonormal,
      ite_eq_left, mul_one]
    convert real_conj_mul (p ij.1) (z ij) using 1
    congr 1
    ring
  · by_cases hi : ij.1 = kl.1
    · have hj : kl.2 ≠ ij.2 := fun hj => h (Prod.ext hi hj.symm)
      simp only [map_smul, hp.2, inner_smul_left, inner_smul_right,
        orthonormal_iff_ite.mp v.orthonormal, ite_eq_right h, ite_eq_right hj,
        mul_zero, Complex.zero_re]
    · simp only [map_smul, hp.2, inner_smul_left, inner_smul_right,
        orthonormal_iff_ite.mp u.orthonormal, ite_eq_right h, ite_eq_right hi,
        mul_zero, zero_mul, Complex.zero_re]

theorem second_cross (u v : HilbertBasis ℕ ℂ E) (S : E →L[ℂ] E) (q : ℕ → ℝ)
    (hq : Spectral v S q) (z : ℕ × ℕ → ℂ) (ij kl : ℕ × ℕ) :
    (inner ℂ (z kl • u kl.1)
      ((inner ℂ (v ij.2) (S (v kl.2))) • (z ij • u ij.1))).re =
      if ij = kl then q ij.2 * ‖z ij‖ ^ 2 else 0 := by
  by_cases h : ij = kl
  · subst kl
    simp only [hq.2, inner_smul_left, inner_smul_right,
      orthonormal_iff_ite.mp u.orthonormal, orthonormal_iff_ite.mp v.orthonormal,
      ite_eq_left, mul_one]
    convert real_conj_mul (q ij.2) (z ij) using 1
    congr 1
    ring
  · by_cases hi : kl.1 = ij.1
    · have hj : ij.2 ≠ kl.2 := fun hj => h (Prod.ext hi.symm hj)
      simp only [hq.2, inner_smul_left, inner_smul_right,
        orthonormal_iff_ite.mp v.orthonormal, ite_eq_right h, ite_eq_right hj,
        mul_zero, zero_mul, Complex.zero_re]
    · simp only [hq.2, inner_smul_left, inner_smul_right,
        orthonormal_iff_ite.mp u.orthonormal, ite_eq_right h, ite_eq_right hi,
        mul_zero, Complex.zero_re]

variable [CompleteSpace E]

theorem trace_first_quadratic (a u v : HilbertBasis ℕ ℂ E)
    (T : E →L[ℂ] E) (p : ℕ → ℝ) (hp : Spectral u T p)
    (s : Finset (ℕ × ℕ)) (z : ℕ × ℕ → ℂ) :
    trace a ((spectralTest u v s z).adjoint * T * spectralTest u v s z) =
      ∑ ij ∈ s, p ij.1 * ‖z ij‖ ^ 2 := by
  have h := hasSum_diagonal_sum_mul_sum a T s
    (fun ij => v ij.2) (fun ij => z ij • u ij.1)
    (fun ij => z ij • u ij.1) (fun ij => v ij.2)
  simp only [first_cross u v T p hp z] at h
  have he : (∑ ij ∈ s, ∑ kl ∈ s, if ij = kl then p ij.1 * ‖z ij‖ ^ 2 else 0) =
      ∑ ij ∈ s, p ij.1 * ‖z ij‖ ^ 2 := by simp
  rw [he] at h
  simpa only [spectralTest, map_sum, adjoint_rankOne, trace] using h.tsum_eq

omit [CompleteSpace E] in
theorem linear_entry (u v : HilbertBasis ℕ ℂ E)
    (T S : E →L[ℂ] E) (p q : ℕ → ℝ) (hT : T.IsSymmetric)
    (hp : Spectral u T p) (hq : Spectral v S q) (z : ℂ) (i j : ℕ) :
    (inner ℂ (z • u i) ((T - S) (v j))).re =
      (p i - q j) * (conj z * inner ℂ (u i) (v j)).re := by
  have he : inner ℂ (u i) (T (v j)) = (p i : ℂ) * inner ℂ (u i) (v j) := by
    calc
      inner ℂ (u i) (T (v j)) = inner ℂ (T (u i)) (v j) := (hT (u i) (v j)).symm
      _ = _ := by rw [hp.2, inner_smul_left]; simp
  simp only [sub_apply, inner_smul_left, inner_sub_right, he, hq.2, inner_smul_right]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

theorem trace_linear (a u v : HilbertBasis ℕ ℂ E)
    (T S : E →L[ℂ] E) (p q : ℕ → ℝ) (hT : T.IsSymmetric)
    (hp : Spectral u T p) (hq : Spectral v S q)
    (s : Finset (ℕ × ℕ)) (z : ℕ × ℕ → ℂ) :
    trace a ((T - S) * (spectralTest u v s z).adjoint) =
      ∑ ij ∈ s, (p ij.1 - q ij.2) *
        (conj (z ij) * inner ℂ (u ij.1) (v ij.2)).re := by
  exact (hasSum_diagonal_mul_sum_adjoint a (T-S) s
    (fun ij => z ij • u ij.1) (fun ij => v ij.2)).tsum_eq.trans
      (Finset.sum_congr rfl (fun ij _ => linear_entry u v T S p q hT hp hq _ _ _))

theorem trace_second_quadratic (a u v : HilbertBasis ℕ ℂ E)
    (S : E →L[ℂ] E) (q : ℕ → ℝ) (hq : Spectral v S q)
    (s : Finset (ℕ × ℕ)) (z : ℕ × ℕ → ℂ) :
    trace a (spectralTest u v s z * S * (spectralTest u v s z).adjoint) =
      ∑ ij ∈ s, q ij.2 * ‖z ij‖ ^ 2 := by
  have h := hasSum_diagonal_sum_mul_sum a S s
    (fun ij => z ij • u ij.1) (fun ij => v ij.2)
    (fun ij => v ij.2) (fun ij => z ij • u ij.1)
  simp only [second_cross u v S q hq z] at h
  have he : (∑ ij ∈ s, ∑ kl ∈ s, if ij = kl then q ij.2 * ‖z ij‖ ^ 2 else 0) =
      ∑ ij ∈ s, q ij.2 * ‖z ij‖ ^ 2 := by simp
  rw [he] at h
  simpa only [spectralTest, map_sum, adjoint_rankOne, trace] using h.tsum_eq

theorem finiteRankTest_spectral (a u v : HilbertBasis ℕ ℂ E)
    (T S : E →L[ℂ] E) (p q : ℕ → ℝ) (hT : T.IsSymmetric)
    (hp : Spectral u T p) (hq : Spectral v S q)
    (s : Finset (ℕ × ℕ)) (z : ℕ × ℕ → ℂ) (t : ℝ) :
    finiteRankTest a T S (spectralTest u v s z) t =
      ∑ ij ∈ s, (2 * (p ij.1 - q ij.2) *
        (conj (z ij) * inner ℂ (u ij.1) (v ij.2)).re -
          (p ij.1 + t * q ij.2) * ‖z ij‖ ^ 2) := by
  rw [finiteRankTest, trace_linear a u v T S p q hT hp hq,
    trace_first_quadratic a u v T p hp, trace_second_quadratic a u v S q hq]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ij hij
  ring

end
end SFLean.Full.W.ENW020
