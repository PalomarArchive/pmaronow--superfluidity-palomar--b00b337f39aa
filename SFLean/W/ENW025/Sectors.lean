module

public import SFLean.W.ENW025.EntropyOperator

@[expose] public section

namespace SFLean.Full.W.ENW025
noncomputable section
open scoped BigOperators Topology ComplexOrder
open SFLean.Full.Entropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {I : Type*}

theorem sector_hasSum_trace (a : HilbertBasis I ℂ E) {k : ℕ}
    {P : Fin k → E →L[ℂ] E} (hP : OrthogonalSectors P)
    {T : E →L[ℂ] E} (hT : Density a T) (i : Fin k) :
    HasSum (diagonal a (P i * T * P i)) (sectorWeight a P T i) := by
  have hh := hasSum_of_positiveTrace a (sector_positive hP hT.1 i)
    (sector_trace_finite a hP hT i)
  rwa [← trace_toReal a (sector_positive hP hT.1 i) (sector_trace_finite a hP hT i)] at hh

theorem sector_entropyOp_positive (a : HilbertBasis I ℂ E) {k : ℕ}
    {P : Fin k → E →L[ℂ] E} (hP : OrthogonalSectors P)
    {T : E →L[ℂ] E} (hT : Density a T) (i : Fin k) :
    (entropyOp (P i * T * P i)).IsPositive := by
  have hw := sector_weights a hP hT
  have hwi : sectorWeight a P T i ≤ 1 := by
    rw [← hw.2]
    exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
  exact Vendor.QuantumTrace.entropyOperator_positive (sector_positive hP hT.1 i)
    ((Vendor.QuantumTrace.norm_le_trace a (sector_positive hP hT.1 i)
      (sector_hasSum_trace a hP hT i)).trans hwi)

theorem sector_finite_entropy (a : HilbertBasis I ℂ E) {k : ℕ}
    {P : Fin k → E →L[ℂ] E} (hP : OrthogonalSectors P)
    {T : E →L[ℂ] E} (hT : Density a T) (hS : FiniteEntropy a (pinch P T))
    (i : Fin k) : FiniteEntropy a (P i * T * P i) := by
  have hp := sector_entropyOp_positive a hP hT
  have hd (j : I) : diagonal a (entropyOp (pinch P T)) j =
      ∑ l, diagonal a (entropyOp (P l * T * P l)) j := by
    rw [entropyOp_pinch a hP hT, diagonal_sum]
  apply Summable.of_nonneg_of_le (fun j => (hp i).re_inner_nonneg_right (a j)) ?_ hS
  intro j
  rw [hd]
  exact Finset.single_le_sum (fun l _ => (hp l).re_inner_nonneg_right (a j))
    (Finset.mem_univ i)

theorem pinch_entropy_sum (a : HilbertBasis I ℂ E) {k : ℕ}
    {P : Fin k → E →L[ℂ] E} (hP : OrthogonalSectors P)
    {T : E →L[ℂ] E} (hT : Density a T) (hS : FiniteEntropy a (pinch P T)) :
    entropy a (pinch P T) = ∑ i, entropy a (P i * T * P i) := by
  have hs (i : Fin k) : HasSum (diagonal a (entropyOp (P i * T * P i)))
      (entropy a (P i * T * P i)) := (sector_finite_entropy a hP hT hS i).hasSum
  have hh := hasSum_sum (s := Finset.univ) (fun i _ => hs i)
  have hd : diagonal a (entropyOp (pinch P T)) =
      fun j => ∑ i, diagonal a (entropyOp (P i * T * P i)) j := by
    rw [entropyOp_pinch a hP hT]
    exact funext (diagonal_sum a _)
  have he : HasSum (diagonal a (entropyOp (pinch P T))) (entropy a (pinch P T)) :=
    hS.hasSum
  rw [hd] at he
  exact he.unique hh

theorem diagonal_entropyOp_smul (a : HilbertBasis I ℂ E) {A : E →L[ℂ] E}
    (hA : A.IsSymmetric) (r : ℝ) (j : I) :
    diagonal a (entropyOp (r • A)) j =
      r * diagonal a (entropyOp A) j + Real.negMulLog r * diagonal a A j := by
  rw [entropyOp_smul A hA r]
  change (inner ℂ (a j) ((r • entropyOp A + Real.negMulLog r • A) (a j))).re = _
  rw [add_apply, inner_add_right, Complex.add_re]
  exact congrArg₂ (· + ·) (diagonal_real_smul a (entropyOp A) r j)
    (diagonal_real_smul a A (Real.negMulLog r) j)

theorem finite_entropy_smul (a : HilbertBasis I ℂ E) {A : E →L[ℂ] E}
    (hA : A.IsSymmetric) (ht : Summable (diagonal a A))
    (hS : FiniteEntropy a A) (r : ℝ) : FiniteEntropy a (r • A) := by
  unfold FiniteEntropy
  rw [funext (diagonal_entropyOp_smul a hA r)]
  exact (hS.mul_left r).add (ht.mul_left (Real.negMulLog r))

theorem entropy_smul (a : HilbertBasis I ℂ E) {A : E →L[ℂ] E}
    (hA : A.IsSymmetric) (ht : Summable (diagonal a A))
    (hS : FiniteEntropy a A) (r : ℝ) :
    entropy a (r • A) = r * entropy a A + Real.negMulLog r * trace a A := by
  change (∑' j, diagonal a (entropyOp (r • A)) j) = _
  simp_rw [diagonal_entropyOp_smul a hA r]
  rw [(hS.mul_left r).tsum_add (ht.mul_left (Real.negMulLog r)),
    tsum_mul_left, tsum_mul_left]
  rfl

theorem sectorState_finite_entropy (a : HilbertBasis I ℂ E) {k : ℕ}
    {P : Fin k → E →L[ℂ] E} (hP : OrthogonalSectors P)
    {T : E →L[ℂ] E} (hT : Density a T) (hS : FiniteEntropy a (pinch P T))
    (i : Fin k) : FiniteEntropy a (sectorState a P T i) := by
  exact finite_entropy_smul a (sector_positive hP hT.1 i).isSymmetric
    (sector_hasSum_trace a hP hT i).summable (sector_finite_entropy a hP hT hS i) _

theorem sector_entropy_split (a : HilbertBasis I ℂ E) {k : ℕ}
    {P : Fin k → E →L[ℂ] E} (hP : OrthogonalSectors P)
    {T : E →L[ℂ] E} (hT : Density a T) (hS : FiniteEntropy a (pinch P T))
    (i : Fin k) :
    entropy a (P i * T * P i) = Real.negMulLog (sectorWeight a P T i) +
      if 0 < sectorWeight a P T i then
        sectorWeight a P T i * entropy a (sectorState a P T i) else 0 := by
  by_cases hi : 0 < sectorWeight a P T i
  · rw [ite_eq_left hi]
    have hD := sector_density a hP hT i hi
    have hF := sectorState_finite_entropy a hP hT hS i
    have he : sectorWeight a P T i • sectorState a P T i = P i * T * P i := by
      rw [sectorState, smul_smul, mul_inv_cancel₀ hi.ne', one_smul]
    calc
      _ = entropy a (sectorWeight a P T i • sectorState a P T i) := by rw [he]
      _ = sectorWeight a P T i * entropy a (sectorState a P T i) +
          Real.negMulLog (sectorWeight a P T i) * trace a (sectorState a P T i) :=
        entropy_smul a hD.1.isSymmetric hD.2.summable hF _
      _ = _ := by rw [show trace a (sectorState a P T i) = 1 from hD.2.tsum_eq]; ring
  · have hz : sectorWeight a P T i = 0 :=
      le_antisymm (le_of_not_gt hi) ((sector_weights a hP hT).1 i)
    rw [ite_eq_right hi, sector_eq_zero a hP hT i hz, hz, Real.negMulLog_zero, zero_add]
    simp [entropy, trace, entropyOp, diagonal]

theorem SectorEntropyIdentityStatement_holds (a : HilbertBasis I ℂ E) :
    SFLean.Full.Entropy.SectorEntropyIdentityStatement a := by
  intro k P hP T hT hS
  refine ⟨sector_weights a hP hT, ?_, ?_⟩
  · intro i hi
    exact ⟨sector_density a hP hT i hi, sectorState_finite_entropy a hP hT hS i⟩
  · rw [pinch_entropy_sum a hP hT hS]
    simp_rw [sector_entropy_split a hP hT hS]
    exact Finset.sum_add_distrib

end
end SFLean.Full.W.ENW025
