module

public import SFLean.Full.Entropy.Fix.TensorCutoff

@[expose] public section

/- Positivity helpers reused from writer ENW022, with the checked cutoff family. -/
namespace SFLean.Full.Entropy.Fix

noncomputable section
open scoped BigOperators ComplexOrder MatrixOrder
open SFLean.Full.Entropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} [Fintype ι]

theorem positive_gram_matrix (T : E →L[ℂ] E) (hT : T.IsPositive) (v : ι → E) :
    Matrix.PosSemidef (fun i j => inner ℂ (v i) (T (v j))) := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    change (starRingEnd ℂ) (inner ℂ (v j) (T (v i))) = inner ℂ (v i) (T (v j))
    rw [inner_conj_symm, hT.inner_left_eq_inner_right]
  · intro x
    have h := hT.inner_nonneg_right (∑ i, x i • v i)
    convert h using 1
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, map_sum, map_smul,
      sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    simp [mul_comm, mul_assoc]

theorem normalized_positive_trace_le_one (M : Matrix ι ι ℂ) (hM : M.PosSemidef) :
    (normalizedMatrix M).PosSemidef ∧ (normalizedMatrix M).trace.re ≤ 1 := by
  have ht : 0 ≤ M.trace.re := (Complex.nonneg_iff.mp hM.trace_nonneg).1
  constructor
  · exact hM.smul (inv_nonneg.mpr ht)
  · by_cases hz : M.trace.re = 0
    · simp [normalizedMatrix, hz]
    · simp [normalizedMatrix, Matrix.trace_smul, hz]

theorem local_matrix_positive_v2 (A B C : Type*)
    [Encodable A] [Encodable B] [Encodable C] :
    LocalMatrixPositiveStatementV2 A B C := by
  intro s hs n
  exact normalized_positive_trace_le_one (localMatrixV2 s n)
    (positive_gram_matrix s.full hs.1.1 (finiteVector3V2 n))

end
end SFLean.Full.Entropy.Fix
