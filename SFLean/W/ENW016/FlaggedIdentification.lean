module

public import SFLean.W.ENW016.Embedding

@[expose] public section

namespace SFLean.Full.W.ENW016

noncomputable section

open SFLean.Full.Entropy
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def flagIndex (n : ℕ) : Fin n ⊕ Unit → ℕ
  | .inl i => i.val
  | .inr _ => n

theorem flagIndex_injective (n : ℕ) : Function.Injective (flagIndex n) := by
  intro i j hij
  rcases i with i | i <;> rcases j with j | j
  · exact congrArg Sum.inl (Fin.ext hij)
  · simp only [flagIndex] at hij
    omega
  · simp only [flagIndex] at hij
    omega
  · cases i
    cases j
    rfl

def flagFrame (a : HilbertBasis ℕ ℂ E) (n : ℕ) : Fin n ⊕ Unit → E :=
  fun i => a (flagIndex n i)

theorem flagFrame_orthonormal (a : HilbertBasis ℕ ℂ E) (n : ℕ) :
    Orthonormal ℂ (flagFrame a n) := a.orthonormal.comp _ (flagIndex_injective n)

theorem matrixOperator_flag (a : HilbertBasis ℕ ℂ E) (T : E →L[ℂ] E) (n : ℕ) :
    matrixOperator (flagFrame a n) (flagMatrix a T n) = flagOperator a T n := by
  simp [matrixOperator, flagFrame, flagIndex, Fintype.sum_sum_type, flagMatrix, flagOperator,
    RCLike.real_smul_eq_coe_smul (K := ℂ)]

theorem flagMatrix_trace (a : HilbertBasis ℕ ℂ E) (T : E →L[ℂ] E) (n : ℕ) :
    (flagMatrix a T n).trace.re = 1 := by
  simp [Matrix.trace, Fintype.sum_sum_type, flagMatrix, diagonal]

theorem coefficientMatrix_posSemidef {d : Type*} [Fintype d] [DecidableEq d]
    (v : d → E) {T : E →L[ℂ] E} (hT : T.IsPositive) :
    Matrix.PosSemidef (fun i j : d => inner ℂ (v i) (T (v j))) := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    change star (inner ℂ (v j) (T (v i))) = inner ℂ (v i) (T (v j))
    exact (inner_conj_symm _ _).trans (hT.isSymmetric (v i) (v j))
  · intro x
    convert hT.inner_nonneg_right (∑ i, x i • v i) using 1
    simp only [dotProduct, Matrix.mulVec, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, Finset.mul_sum, map_sum,
      map_smul, RCLike.star_def, Pi.star_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem flagMatrix_posSemidef_of_flagOperator_pos (a : HilbertBasis ℕ ℂ E)
    (T : E →L[ℂ] E) (n : ℕ) (hT : (flagOperator a T n).IsPositive) :
    (flagMatrix a T n).PosSemidef := by
  have heq : flagMatrix a T n =
      (fun i j => inner ℂ (flagFrame a n i) (flagOperator a T n (flagFrame a n j))) := by
    ext i j
    rw [← matrixOperator_flag]
    exact (matrixOperator_entry _ (flagFrame_orthonormal a n) _ i j).symm
  rw [heq]
  exact coefficientMatrix_posSemidef _ hT

variable [CompleteSpace E]

/-- The frozen identification of flagged spectral and finite regularization values. -/
theorem FlaggedRelativeIdentificationStatement_holds (a : HilbertBasis ℕ ℂ E) :
    SFLean.Full.Entropy.FlaggedRelativeIdentificationStatement a := by
  intro r s n _ hs he1 he2
  have hfirst : s.first = matrixOperator (flagFrame a n) (flagMatrix a r.first n) :=
    he1.trans (matrixOperator_flag a r.first n).symm
  have hsecond : s.second = matrixOperator (flagFrame a n) (flagMatrix a r.second n) :=
    he2.trans (matrixOperator_flag a r.second n).symm
  have hM : (flagMatrix a r.first n).PosSemidef :=
    flagMatrix_posSemidef_of_flagOperator_pos a r.first n (he1 ▸ hs.1.1)
  have hN : (flagMatrix a r.second n).PosSemidef :=
    flagMatrix_posSemidef_of_flagOperator_pos a r.second n (he2 ▸ hs.2.1.1)
  exact relativeEntropy_matrixOperator s.firstBasis s.firstEigenvalue s.secondBasis s.secondEigenvalue
    (flagFrame a n) (flagFrame_orthonormal a n) hM hN
    (flagMatrix_trace a r.first n) (flagMatrix_trace a r.second n)
    (hfirst ▸ hs.1.1.isSymmetric) (hsecond ▸ hs.2.1.1.isSymmetric)
    (hfirst ▸ hs.2.2.1) (hsecond ▸ hs.2.2.2)

end

end SFLean.Full.W.ENW016
