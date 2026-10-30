module

public import SFLean.Full.Response.TraceNodes
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped BigOperators ComplexConjugate

namespace SFLean.Full.W.WRX026
open SFLean.Full.Operators SFLean.Full.Response SFLean.Full.Defs

section Finite
variable {d : ℕ} (Q A : Matrix (Fin d) (Fin d) ℂ)
    (hQ : Q.conjTranspose * Q = 1) (hQ' : Q * Q.conjTranspose = 1)

include hQ' in
theorem diagonal_column (w : Fin d → ℂ)
    (hA : Q.conjTranspose * A * Q = Matrix.diagonal w) (i : Fin d) :
    A.mulVec (fun j => Q j i) = w i • (fun j => Q j i) := by
  have he : A * Q = Q * Matrix.diagonal w := by
    rw [← hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ', one_mul]
  funext j
  have hej := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M j i) he
  rw [Matrix.mul_diagonal] at hej
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Pi.smul_apply, smul_eq_mul, mul_comm] using congrArg
      (fun z : ℂ => z) hej

include hQ hQ' in
theorem trace_exp_diagonal (w : Fin d → ℂ)
    (hA : Q.conjTranspose * A * Q = Matrix.diagonal w) :
    Matrix.trace (NormedSpace.exp A) = ∑ i, NormedSpace.exp (w i) := by
  let U : (Matrix (Fin d) (Fin d) ℂ)ˣ := ⟨Q, Q.conjTranspose, hQ', hQ⟩
  have hex : NormedSpace.exp (Matrix.diagonal w) =
      Q.conjTranspose * NormedSpace.exp A * Q := by
    rw [← hA]
    exact Matrix.exp_units_conj' U A
  calc
    Matrix.trace (NormedSpace.exp A) =
        Matrix.trace (Q.conjTranspose * NormedSpace.exp A * Q) := by
          rw [Matrix.trace_mul_cycle, hQ', one_mul]
    _ = _ := by simp only [← hex, Matrix.exp_diagonal, Matrix.trace_diagonal,
      Pi.coe_exp]
end Finite

variable {N : ℕ} {L : Length} {a : ℝ} (B : EnergyBlocks N L a)
  (k : ℕ) (Q : Matrix (Fin (B.size k)) (Fin (B.size k)) ℂ)
  (p : Fin 3 → Fin (B.size k) → ℝ)
  (hQ : Q.conjTranspose * Q = 1) (hQ' : Q * Q.conjTranspose = 1)
  (hp : ∀ b, Q.conjTranspose * B.momentum k b * Q =
    Matrix.diagonal (fun i => (p b i : ℂ)))

def momentumValue (p : Fin 3 → Fin (B.size k) → ℝ) (ϑ : R3)
    (i : Fin (B.size k)) : ℝ := ∑ b : Fin 3, ϑ b * p b i

include hp in
theorem momentum_diagonal (ϑ : R3) :
    Q.conjTranspose * blockMomentum B k ϑ * Q =
      Matrix.diagonal (fun i => (momentumValue B k p ϑ i : ℂ)) := by
  simp only [blockMomentum, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, hp]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [momentumValue, Matrix.sum_apply, Matrix.smul_apply,
      Complex.ofReal_sum, Complex.ofReal_mul]
  · simp [Matrix.sum_apply, Matrix.smul_apply, hij]

include hQ hp in
theorem hamiltonian_diagonal (ϑ : R3) :
    Q.conjTranspose * blockHamiltonian B k ϑ * Q =
      Matrix.diagonal (fun i =>
        ((B.energy k + N * ‖ϑ‖ ^ 2 / L.val ^ 2 +
          2 / L.val * momentumValue B k p ϑ i : ℝ) : ℂ)) := by
  simp only [blockHamiltonian, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, mul_one, hQ, momentum_diagonal B k Q p hp ϑ]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [Complex.ofReal_add, Complex.ofReal_mul]
  · simp [hij]

include hQ hQ' hp in
theorem block_trace_diagonal (β : Paths.Duration) (ϑ : R3) :
    blockTraceTerm B β ϑ k =
      ∑ i, (Real.exp (-β.val * B.energy k -
        2 * β.val / L.val * momentumValue B k p ϑ i) : ℂ) := by
  have hd : Q.conjTranspose *
      (((-2 * β.val / L.val : ℝ) : ℂ) • blockMomentum B k ϑ) * Q =
      Matrix.diagonal (fun i =>
        (((-2 * β.val / L.val) * momentumValue B k p ϑ i : ℝ) : ℂ)) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, momentum_diagonal B k Q p hp ϑ,
      ← Matrix.diagonal_smul]
    congr 1
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  rw [blockTraceTerm, trace_exp_diagonal Q _ hQ hQ' _ hd, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
    ← Real.exp_add]
  congr 2
  ring

end SFLean.Full.W.WRX026
