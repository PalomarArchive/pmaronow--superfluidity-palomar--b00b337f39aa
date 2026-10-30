module

public import SFLean.W.ENW025.Trace

@[expose] public section

namespace SFLean.Full.W.ENW025
noncomputable section
open scoped BigOperators Topology ComplexOrder
open SFLean.Full.Entropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {I : Type*}

omit [CompleteSpace E] in
theorem clm_ext_basis (a : HilbertBasis I ℂ E) {A B : E →L[ℂ] E}
    (h : ∀ i, A (a i) = B (a i)) : A = B := by
  ext x
  have hA := A.hasSum (a.hasSum_repr x)
  have hB := B.hasSum (a.hasSum_repr x)
  simp only [map_smul, h] at hA
  simp only [map_smul] at hB
  exact hA.unique hB

theorem entropyOp_smul (A : E →L[ℂ] E) (hA : A.IsSymmetric) (r : ℝ) :
    entropyOp (r • A) = r • entropyOp A + Real.negMulLog r • A := by
  rw [entropyOp, ← cfc_comp_const_mul r Real.negMulLog A
    Real.continuous_negMulLog.continuousOn hA.isSelfAdjoint]
  have hf : (fun x : ℝ => Real.negMulLog (r * x)) =
      (fun x => r * Real.negMulLog x + Real.negMulLog r * x) := by
    funext x
    rw [Real.negMulLog_mul]
    ring
  rw [hf, cfc_add A (fun x => r * Real.negMulLog x) (fun x => Real.negMulLog r * x)
    (continuous_const.mul Real.continuous_negMulLog).continuousOn
    (continuous_const.mul continuous_id).continuousOn,
    cfc_const_mul r Real.negMulLog A Real.continuous_negMulLog.continuousOn,
    cfc_const_mul_id (Real.negMulLog r) A hA.isSelfAdjoint]
  rfl

theorem entropyOp_block {J : Type*} (b : HilbertBasis J ℂ E)
    {A S Q : E →L[ℂ] E} (hA : A.IsSymmetric) (hS : S.IsSymmetric)
    (p : J → ℝ) (hp : ∀ j, S (b j) = (p j : ℂ) • b j)
    (hAQ : A * Q = A) (hQS : Q * S = A) :
    entropyOp A = Q * entropyOp S := by
  apply clm_ext_basis b
  intro j
  have hAQx : A (Q (b j)) = A (b j) := congrArg (fun C : E →L[ℂ] E => C (b j)) hAQ
  have hvec : A (Q (b j)) = (p j : ℂ) • Q (b j) := by
    rw [hAQx, ← hQS, mul_apply_eq_comp, hp, map_smul]
  have hzero : A (b j - Q (b j)) = (0 : ℂ) • (b j - Q (b j)) := by
    rw [map_sub, hAQx, sub_self, zero_smul]
  have hv := Vendor.QuantumTrace.entropyOperator_apply_eigenvector hA hvec
  have hz := Vendor.QuantumTrace.entropyOperator_apply_eigenvector hA hzero
  have hs := Vendor.QuantumTrace.entropyOperator_apply_eigenvector hS (hp j)
  change entropyOp A (Q (b j)) = _ at hv
  change entropyOp A (b j - Q (b j)) = _ at hz
  change entropyOp S (b j) = _ at hs
  have he : b j = Q (b j) + (b j - Q (b j)) := by abel
  calc
    _ = entropyOp A (Q (b j)) + entropyOp A (b j - Q (b j)) := by
      conv_lhs => rw [he, map_add]
    _ = (Real.negMulLog (p j) : ℂ) • Q (b j) := by rw [hv, hz]; simp
    _ = _ := by rw [mul_apply_eq_comp, hs, map_smul]

theorem sector_mul_projection {k : ℕ} {P : Fin k → E →L[ℂ] E}
    (hP : OrthogonalSectors P) (T : E →L[ℂ] E) (i : Fin k) :
    (P i * T * P i) * P i = P i * T * P i := by
  rw [mul_assoc, (hP.1 i).2]

theorem projection_mul_pinch {k : ℕ} {P : Fin k → E →L[ℂ] E}
    (hP : OrthogonalSectors P) (T : E →L[ℂ] E) (i : Fin k) :
    P i * pinch P T = P i * T * P i := by
  rw [pinch, Finset.mul_sum]
  rw [Finset.sum_eq_single i]
  · rw [← mul_assoc, ← mul_assoc, (hP.1 i).2]
  · intro j _ hji
    rw [← mul_assoc, ← mul_assoc, hP.2.1 i j hji.symm, zero_mul, zero_mul]
  · simp

theorem entropyOp_pinch (a : HilbertBasis I ℂ E) {k : ℕ}
    {P : Fin k → E →L[ℂ] E} (hP : OrthogonalSectors P)
    {T : E →L[ℂ] E} (hT : Density a T) :
    entropyOp (pinch P T) = ∑ i, entropyOp (P i * T * P i) := by
  have hD := pinch_density a hP hT
  obtain ⟨J, b, p, _, _, hp⟩ := Vendor.QuantumTrace.exists_positive_eigenbasis a hD.1 hD.2
  have he (i : Fin k) : entropyOp (P i * T * P i) = P i * entropyOp (pinch P T) :=
    entropyOp_block b (sector_positive hP hT.1 i).isSymmetric hD.1.isSymmetric p hp
      (sector_mul_projection hP T i) (projection_mul_pinch hP T i)
  simp_rw [he]
  rw [← Finset.sum_mul, hP.2.2, one_mul]

end
end SFLean.Full.W.ENW025
