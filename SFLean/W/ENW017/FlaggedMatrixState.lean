module

public import SFLean.Full.Entropy.Mixture

@[expose] public section

namespace SFLean.Full.W.ENW017

open scoped BigOperators ComplexOrder MatrixOrder
open SFLean.Full.Entropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Every finite family of vectors compresses a positive operator to a positive matrix. -/
theorem finite_compression_positive {ι : Type*} [Fintype ι]
    (v : ι → E) {T : E →L[ℂ] E} (hT : T.IsPositive) :
    Matrix.PosSemidef (fun i j => inner ℂ (v i) (T (v j))) := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    change star (inner ℂ (v j) (T (v i))) = inner ℂ (v i) (T (v j))
    rw [← starRingEnd_apply, inner_conj_symm]
    exact hT.isSymmetric (v i) (v j)
  · intro x
    have h := hT.inner_nonneg_right (∑ i, x i • v i)
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, Finset.mul_sum] at h
    rw [Finset.sum_comm] at h
    simpa only [Matrix.mulVec, dotProduct, Pi.star_apply, starRingEnd_apply,
      Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using h

/-- The retained diagonal mass is bounded by the full trace of a density operator. -/
theorem finite_diagonal_sum_le_one (a : HilbertBasis ℕ ℂ E)
    {T : E →L[ℂ] E} (hT : Density a T) (n : ℕ) :
    ∑ i : Fin n, diagonal a T i.val ≤ 1 := by
  rw [Fin.sum_univ_eq_sum_range, ← hT.2.tsum_eq]
  exact hT.2.summable.sum_le_tsum (Finset.range n)
    (fun i _ => hT.1.re_inner_nonneg_right (a i))

/-- The flag restores the real trace exactly, for every operator and cutoff. -/
theorem flagMatrix_trace (a : HilbertBasis ℕ ℂ E)
    (T : E →L[ℂ] E) (n : ℕ) : (flagMatrix a T n).trace.re = 1 := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, flagMatrix, diagonal]

/-- Extend the compression by zero and add the nonnegative discarded mass on the flag. -/
theorem flagMatrix_positive (a : HilbertBasis ℕ ℂ E)
    {T : E →L[ℂ] E} (hT : Density a T) (n : ℕ) :
    (flagMatrix a T n).PosSemidef := by
  classical
  let v : Fin n ⊕ Unit → E := Sum.elim (fun i => a i.val) (fun _ => 0)
  let w : Fin n ⊕ Unit → ℂ := Sum.elim (fun _ => 0)
    (fun _ => ((1 - ∑ i : Fin n, diagonal a T i.val : ℝ) : ℂ))
  have hw : 0 ≤ w := by
    intro i
    rcases i with i | i
    · simp [w]
    · change 0 ≤ ((1 - ∑ i : Fin n, diagonal a T i.val : ℝ) : ℂ)
      exact RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr (finite_diagonal_sum_le_one a hT n))
  have heq : flagMatrix a T n =
      Matrix.of (fun i j => inner ℂ (v i) (T (v j))) + Matrix.diagonal w := by
    ext i j
    rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩ <;>
      simp [flagMatrix, v, w, Matrix.diagonal]
  rw [heq]
  exact (finite_compression_positive v hT.1).add (Matrix.PosSemidef.diagonal hw)

/-- The exact finite compression with its discarded-mass flag is a density matrix. -/
theorem FlaggedMatrixStateStatement_holds (a : HilbertBasis ℕ ℂ E) :
    SFLean.Full.Entropy.FlaggedMatrixStateStatement a := by
  intro T hT n
  exact ⟨flagMatrix_positive a hT n, flagMatrix_trace a T n⟩

end SFLean.Full.W.ENW017
