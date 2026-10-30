module

public import SFLean.Full.Response.DerivativeNodes
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace SFLean.Full.W.WRX009

theorem trace_exp_hermitian {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ}
    (hP : P.IsHermitian) (z : ℂ) :
    Matrix.trace (NormedSpace.exp (z • P)) =
      ∑ i, Complex.exp (z * (hP.eigenvalues i : ℂ)) := by
  have hs : z • P = (hP.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      Matrix.diagonal (fun i => z * (hP.eigenvalues i : ℂ)) *
        star (hP.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) := by
    conv_lhs => rw [hP.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    rfl
  rw [hs]
  have he := Matrix.exp_units_conj (Unitary.toUnits hP.eigenvectorUnitary)
    (Matrix.diagonal (fun i => z * (hP.eigenvalues i : ℂ)))
  change NormedSpace.exp ((hP.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) * _ *
    star (hP.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) =
      (hP.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) * _ *
        star (hP.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) at he
  rw [he]
  have ht := Matrix.trace_units_conj (Unitary.toUnits hP.eigenvectorUnitary)
    (NormedSpace.exp (Matrix.diagonal (fun i => z * (hP.eigenvalues i : ℂ))))
  change Matrix.trace ((hP.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) * _ *
    star (hP.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) = _ at ht
  rw [ht, Matrix.exp_diagonal, Matrix.trace_diagonal]
  simp [← Complex.exp_eq_exp_ℂ]

theorem trace_pow_hermitian {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ}
    (hP : P.IsHermitian) (j : ℕ) :
    Matrix.trace (P ^ j) = ∑ i, ((hP.eigenvalues i : ℂ) ^ j) := by
  conv_lhs => rw [hP.spectral_theorem]
  rw [← map_pow]
  simp only [Unitary.conjStarAlgAut_apply, Matrix.diagonal_pow]
  have ht := Matrix.trace_units_conj (Unitary.toUnits hP.eigenvectorUnitary)
    (Matrix.diagonal ((RCLike.ofReal ∘ hP.eigenvalues) ^ j))
  change Matrix.trace ((hP.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) * _ *
    star (hP.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) = _ at ht
  rw [ht, Matrix.trace_diagonal]
  rfl

def characterJet (d : ℕ) (p : Fin d → ℝ) (c w : ℝ) (j : ℕ) (s : ℝ) : ℂ :=
  (w : ℂ) * ∑ i, (Complex.I * (c * p i : ℝ)) ^ j *
    Complex.exp ((s : ℂ) * (Complex.I * (c * p i : ℝ)))

theorem characterJet_hasDerivAt (d : ℕ) (p : Fin d → ℝ) (c w : ℝ)
    (j : ℕ) (s : ℝ) :
    HasDerivAt (characterJet d p c w j) (characterJet d p c w (j + 1) s) s := by
  unfold characterJet
  have he (i : Fin d) :=
    (((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const
      (Complex.I * (c * p i : ℝ))).cexp).const_mul ((Complex.I * (c * p i : ℝ)) ^ j)
  simpa [characterJet, pow_succ, mul_assoc, mul_left_comm, mul_comm] using
    (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => he i)).const_mul (w : ℂ)

theorem characterJet_contDiff (d : ℕ) (p : Fin d → ℝ) (c w : ℝ)
    (j : ℕ) : ContDiff ℝ 2 (characterJet d p c w j) := by
  unfold characterJet
  apply contDiff_const.mul
  apply ContDiff.sum
  intro i _
  exact contDiff_const.mul ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp)

theorem characterJet_iteratedDeriv (d : ℕ) (p : Fin d → ℝ) (c w : ℝ)
    (j : ℕ) : iteratedDeriv j (characterJet d p c w 0) = characterJet d p c w j := by
  induction j with
  | zero => rfl
  | succ j hj =>
    rw [iteratedDeriv_succ, hj]
    funext s
    exact (characterJet_hasDerivAt d p c w j s).deriv

theorem characterJet_norm_bound (d : ℕ) (p : Fin d → ℝ) (c w : ℝ)
    (hw : 0 ≤ w) (j : ℕ) (hj : j ≤ 2) (s : ℝ) :
    ‖characterJet d p c w j s‖ ≤ w * ∑ i, (1 + (c * p i) ^ 2) := by
  rw [characterJet, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
  apply mul_le_mul_of_nonneg_left _ hw
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  rw [norm_mul, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, zero_mul, sub_zero, Real.exp_zero, mul_one]
  rw [norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  interval_cases j
  · simp only [pow_zero]
    nlinarith [sq_nonneg (c * p i)]
  · simp only [pow_one]
    nlinarith [sq_nonneg (|c * p i| - 1), sq_abs (c * p i)]
  · nlinarith [sq_abs (c * p i)]

theorem characterJet_zero (d : ℕ) (p : Fin d → ℝ) (c w : ℝ) (j : ℕ) :
    characterJet d p c w j 0 = (w : ℂ) * (Complex.I * (c : ℂ)) ^ j *
      ∑ i, (p i : ℂ) ^ j := by
  simp only [characterJet, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Complex.ofReal_mul, mul_pow, mul_assoc]

end SFLean.Full.W.WRX009
