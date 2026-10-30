module

public import SFLean.Full.Response.TraceNodes
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

noncomputable section

namespace SFLean.Full.W.WRX027

open SFLean.Full.Defs SFLean.Full.Operators SFLean.Full.Response
open scoped BigOperators

theorem trace_exp_of_diagonalization (d : ℕ) (Q A : Matrix (Fin d) (Fin d) ℂ)
    (v : Fin d → ℝ) (hQ : Q.conjTranspose * Q = 1) (hQQ : Q * Q.conjTranspose = 1)
    (hA : Q.conjTranspose * A * Q = Matrix.diagonal (fun i => (v i : ℂ))) :
    Matrix.trace (NormedSpace.exp A) = ∑ i, (Real.exp (v i) : ℂ) := by
  let U : (Matrix (Fin d) (Fin d) ℂ)ˣ := ⟨Q, Q.conjTranspose, hQQ, hQ⟩
  have hrec : A = Q * Matrix.diagonal (fun i => (v i : ℂ)) * Q.conjTranspose := by
    rw [← hA]
    simp only [Matrix.mul_assoc, hQQ, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hQQ, Matrix.one_mul]
  rw [hrec]
  change Matrix.trace (NormedSpace.exp
    ((U : Matrix (Fin d) (Fin d) ℂ) * Matrix.diagonal (fun i => (v i : ℂ)) *
      ((U⁻¹ : (Matrix (Fin d) (Fin d) ℂ)ˣ) : Matrix (Fin d) (Fin d) ℂ))) = _
  rw [Matrix.exp_units_conj, Matrix.trace_units_conj, Matrix.exp_diagonal]
  simp [← Complex.exp_eq_exp_ℂ]

def jointVector {d : ℕ} (p : Fin 3 → Fin d → ℝ) (i : Fin d) : R3 :=
  WithLp.toLp 2 (fun b => p b i)

theorem trace_exp_joint (d : ℕ) (P : Fin 3 → Matrix (Fin d) (Fin d) ℂ)
    (Q : Matrix (Fin d) (Fin d) ℂ) (p : Fin 3 → Fin d → ℝ)
    (hQ : Q.conjTranspose * Q = 1) (hQQ : Q * Q.conjTranspose = 1)
    (hd : ∀ b, Q.conjTranspose * P b * Q = Matrix.diagonal (fun i => (p b i : ℂ)))
    (c : ℝ) (x : R3) :
    Matrix.trace (NormedSpace.exp ((c : ℂ) • ∑ b, (x b : ℂ) • P b)) =
      ∑ i, (Real.exp (c * inner ℝ (jointVector p i) x) : ℂ) := by
  apply trace_exp_of_diagonalization d Q _ _ hQ hQQ
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, hd]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [Matrix.diagonal, Matrix.sum_apply, Matrix.smul_apply, jointVector,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum,
      Complex.ofReal_sum, Complex.ofReal_mul]
  · simp [Matrix.diagonal, Matrix.sum_apply, Matrix.smul_apply, hij]

theorem blockScalar_sum {N : ℕ} {L : Length} {a : ℝ} (B : EnergyBlocks N L a)
    (k : ℕ) (c : Fin (B.size k) → ℂ) :
    blockScalar B k c = ∑ i, c i • scalar (B.vector k i) := by
  simp [blockScalar, blockJet, scalar]

theorem diagonalization_column (d : ℕ) (P Q : Matrix (Fin d) (Fin d) ℂ)
    (p : Fin d → ℝ) (hQQ : Q * Q.conjTranspose = 1)
    (hd : Q.conjTranspose * P * Q = Matrix.diagonal (fun i => (p i : ℂ)))
    (i : Fin d) :
    P.mulVec (fun j => Q j i) = (p i : ℂ) • (fun j => Q j i) := by
  have hPQ : P * Q = Q * Matrix.diagonal (fun i => (p i : ℂ)) := by
    simpa [← Matrix.mul_assoc, hQQ] using congrArg (fun M => Q * M) hd
  funext j
  change (P * Q) j i = (p i : ℂ) * Q j i
  rw [hPQ, Matrix.mul_diagonal]
  exact mul_comm _ _

theorem blockScalar_column_norm_sq {N : ℕ} {L : Length} {a : ℝ}
    (B : EnergyBlocks N L a) (hB : SpectralBlocks B) (k : ℕ)
    (Q : Matrix (Fin (B.size k)) (Fin (B.size k)) ℂ)
    (hQ : Q.conjTranspose * Q = 1) (i : Fin (B.size k)) :
    ‖blockScalar B k (fun j => Q j i)‖ ^ 2 = 1 := by
  have ho : Orthonormal ℂ (fun j : Fin (B.size k) => scalar (B.vector k j)) :=
    hB.2.2.2.1.comp (fun j => ⟨k, j⟩) (by intro u v h; cases h; rfl)
  have hi : inner ℂ (blockScalar B k (fun j => Q j i))
      (blockScalar B k (fun j => Q j i)) = 1 := by
    rw [blockScalar_sum, ho.inner_sum (fun j => Q j i) (fun j => Q j i) Finset.univ]
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using
      congrArg (fun M => M i i) hQ
  rw [@norm_sq_eq_re_inner ℂ, hi]
  rfl

theorem blockScalar_smul {N : ℕ} {L : Length} {a : ℝ} (B : EnergyBlocks N L a)
    (k : ℕ) (z : ℂ) (c : Fin (B.size k) → ℂ) :
    blockScalar B k (z • c) = z • blockScalar B k c := by
  simp [blockScalar_sum, Finset.smul_sum, smul_smul]

theorem jointVector_energy_bound {N : ℕ} {L : Length} {a : ℝ}
    (B : EnergyBlocks N L a) (hB : SpectralBlocks B) (hE : MomentumEnergyBound B) (k : ℕ)
    (Q : Matrix (Fin (B.size k)) (Fin (B.size k)) ℂ) (p : Fin 3 → Fin (B.size k) → ℝ)
    (hQ : Q.conjTranspose * Q = 1) (hQQ : Q * Q.conjTranspose = 1)
    (hd : ∀ b, Q.conjTranspose * B.momentum k b * Q =
      Matrix.diagonal (fun i => (p b i : ℂ))) (i : Fin (B.size k)) :
    ‖jointVector p i‖ ≤ Real.sqrt (N * B.energy k) := by
  have hn := blockScalar_column_norm_sq B hB k Q hQ i
  have hv (b : Fin 3) :
      blockScalar B k ((B.momentum k b).mulVec (fun j => Q j i)) =
        (p b i : ℂ) • blockScalar B k (fun j => Q j i) := by
    rw [diagonalization_column _ _ Q (p b) hQQ (hd b) i, blockScalar_smul]
  have hb := hE k (fun j => Q j i)
  simp_rw [hv, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, hn, mul_one] at hb
  apply Real.le_sqrt_of_sq_le
  simpa [jointVector, EuclideanSpace.real_norm_sq_eq] using hb

end SFLean.Full.W.WRX027
