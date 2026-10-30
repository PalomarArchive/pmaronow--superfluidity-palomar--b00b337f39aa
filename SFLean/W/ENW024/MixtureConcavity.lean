module

public import SFLean.Full.Entropy.Sectors
public import SFLean.Full.Entropy.Vendor.EntropyBounds

@[expose] public section

namespace SFLean.Full.W.ENW024
noncomputable section
open scoped BigOperators
open SFLean.Full.Entropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {I J : Type*}

/-- The diagonal is affine under a finite mixture. -/
theorem diagonal_mixture {k : ℕ} (a : HilbertBasis I ℂ E) (w : Fin k → ℝ)
    (T : Fin k → E →L[ℂ] E) (j : I) :
    diagonal a (mixture w T) j = ∑ i, w i * diagonal a (T i) j := by
  simp [diagonal, mixture, inner_sum, inner_smul_right_eq_smul]

variable [CompleteSpace E]

/-- A finite probability mixture of density operators is a density operator. -/
theorem density_mixture {k : ℕ} (a : HilbertBasis I ℂ E) (w : Fin k → ℝ)
    (T : Fin k → E →L[ℂ] E) (hw : ProbabilityWeights w)
    (hT : ∀ i, Density a (T i)) : Density a (mixture w T) := by
  constructor
  · apply ContinuousLinearMap.nonneg_iff_isPositive.mp
    exact Finset.sum_nonneg (fun i _ =>
      smul_nonneg (hw.1 i) (ContinuousLinearMap.nonneg_iff_isPositive.mpr (hT i).1))
  · have h := hasSum_sum (s := Finset.univ)
      (fun i _ => ((hT i).2).mul_left (w i))
    simpa only [← diagonal_mixture, mul_one, hw.2] using h

/-- The finite entropy sum has the same value in any complete Hilbert basis. -/
theorem hasSum_entropy_basis (a : HilbertBasis I ℂ E) (b : HilbertBasis J ℂ E)
    {T : E →L[ℂ] E} (hT : Density a T) (hF : FiniteEntropy a T) :
    HasSum (diagonal b (entropyOp T)) (entropy a T) := by
  exact Vendor.QuantumTrace.hasSum_trace_basis a b
    (Vendor.QuantumTrace.entropyOperator_positive hT.1
      (Vendor.QuantumTrace.norm_le_trace a hT.1 hT.2)) hF.hasSum

/-- Scalar Jensen bounds the mixture of entropy diagonals in every basis. -/
theorem entropy_diagonal_mixture_le {k : ℕ} (a : HilbertBasis I ℂ E)
    (b : HilbertBasis J ℂ E) (w : Fin k → ℝ) (T : Fin k → E →L[ℂ] E)
    (hw : ProbabilityWeights w) (hT : ∀ i, Density a (T i)) (j : J) :
    (∑ i, w i * diagonal b (entropyOp (T i)) j) ≤
      Real.negMulLog (diagonal b (mixture w T) j) := by
  calc
    _ ≤ ∑ i, w i * Real.negMulLog (diagonal b (T i) j) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hw.1 i)
      exact Vendor.QuantumTrace.entropyOperator_quadratic_le a
        (hT i).1 (hT i).2 (b j) (b.orthonormal.norm_eq_one j)
    _ ≤ Real.negMulLog (diagonal b (mixture w T) j) := by
      rw [diagonal_mixture]
      exact Real.concaveOn_negMulLog.le_map_sum (fun i _ => hw.1 i) hw.2
        (fun i _ => (hT i).1.re_inner_nonneg_right (b j))

/-- Entropy is concave on the stated finite-entropy domain. -/
theorem MixtureEntropyConcavityStatement_holds (a : HilbertBasis I ℂ E) :
    SFLean.Full.Entropy.MixtureEntropyConcavityStatement a := by
  intro k w T hw hT hF
  have hD := density_mixture a w T hw (fun i => (hT i).1)
  obtain ⟨J, b, p, _, _, he⟩ :=
    Vendor.QuantumTrace.exists_positive_eigenbasis a hD.1 hD.2
  have hleft : HasSum (fun j => ∑ i, w i * diagonal b (entropyOp (T i)) j)
      (∑ i, w i * entropy a (T i)) :=
    hasSum_sum (fun i _ =>
      (hasSum_entropy_basis a b (hT i).1 (hT i).2).mul_left (w i))
  have hright := hasSum_entropy_basis a b hD hF
  apply hasSum_le _ hleft hright
  intro j
  have hd : diagonal b (mixture w T) j = p j := by
    dsimp only [diagonal]
    rw [he j, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one]
    simp
  have hS : diagonal b (entropyOp (mixture w T)) j = Real.negMulLog (p j) := by
    change (inner ℂ (b j)
      (Vendor.QuantumTrace.entropyOperator (mixture w T) (b j))).re = _
    rw [Vendor.QuantumTrace.entropyOperator_apply_eigenvector hD.1.isSymmetric (he j),
      inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one]
    simp
  rw [hS, ← hd]
  exact entropy_diagonal_mixture_le a b w T hw (fun i => (hT i).1) j

end
end SFLean.Full.W.ENW024
