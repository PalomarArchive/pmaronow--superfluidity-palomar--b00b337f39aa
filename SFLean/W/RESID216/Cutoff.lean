module

public import SFLean.W.ENW014.Distance
public import SFLean.W.ENW009.TraceExpansion

@[expose] public section

noncomputable section
open Filter ContinuousLinearMap InnerProductSpace
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID216
open SFLean.Full.Entropy SFLean.Full.Entropy.Vendor.QuantumTrace
open SFLean.Full.W.ENW014

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem finite_rankOne_bound {J : Type*} (b : HilbertBasis J ℂ E)
    (x y : E) (c : ℂ) (s : Finset J) :
    ∑ j ∈ s, ‖inner ℂ (b j) ((c • rankOne ℂ x y) (b j))‖ ≤ ‖c‖ * ‖x‖ * ‖y‖ := by
  have hsum := b.summable_inner_mul_inner y x
  have hb : (∑ j ∈ s, ‖inner ℂ y (b j) * inner ℂ (b j) x‖) ≤ ‖y‖ * ‖x‖ :=
    (hsum.norm.sum_le_tsum s (fun _ _ => norm_nonneg _)).trans
      (ENW009.inner_product_norm_sum_le b y x)
  calc
    _ = ‖c‖ * ∑ j ∈ s, ‖inner ℂ y (b j) * inner ℂ (b j) x‖ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [smul_apply, rankOne_apply, inner_smul_right, norm_mul]
    _ ≤ ‖c‖ * (‖y‖ * ‖x‖) := mul_le_mul_of_nonneg_left hb (norm_nonneg c)
    _ = _ := by ring

omit [CompleteSpace E] in
theorem finite_sum_bound {I J : Type*} (b : HilbertBasis J ℂ E)
    (s : Finset J) (t : Finset I) (A : I → E →L[ℂ] E) :
    ∑ j ∈ s, ‖inner ℂ (b j) ((∑ i ∈ t, A i) (b j))‖ ≤
      ∑ i ∈ t, ∑ j ∈ s, ‖inner ℂ (b j) (A i (b j))‖ := by
  calc
    _ ≤ ∑ j ∈ s, ∑ i ∈ t, ‖inner ℂ (b j) (A i (b j))‖ := by
      apply Finset.sum_le_sum
      intro j _
      simp only [sum_apply, inner_sum]
      exact norm_sum_le _ _
    _ = _ := Finset.sum_comm

def blockDifference (a : HilbertBasis ℕ ℂ E) (T S : E →L[ℂ] E) (m : ℕ) : ℝ :=
  (∑ i : Fin m, ∑ k : Fin m, ‖inner ℂ (a i.val) ((T - S) (a k.val))‖) +
    |lostMass a T m - lostMass a S m|

omit [CompleteSpace E] in
theorem flag_sub_eq (a : HilbertBasis ℕ ℂ E) (T S : E →L[ℂ] E) (m : ℕ) :
    flagOperator a T m - flagOperator a S m =
      (∑ i : Fin m, ∑ k : Fin m,
        inner ℂ (a i.val) ((T-S) (a k.val)) • rankOne ℂ (a i.val) (a k.val)) +
      ((lostMass a T m - lostMass a S m : ℝ) : ℂ) • rankOne ℂ (a m) (a m) := by
  simp only [flagOperator, lostMass, sub_apply, inner_sub_right, sub_smul,
    Finset.sum_sub_distrib, RCLike.real_smul_eq_coe_smul (K := ℂ),
    Complex.ofReal_sub, Complex.ofReal_one, one_smul]
  push_cast
  module

omit [CompleteSpace E] in
theorem finite_flag_sub_bound {J : Type*} (a : HilbertBasis ℕ ℂ E)
    (b : HilbertBasis J ℂ E) (T S : E →L[ℂ] E) (m : ℕ) (s : Finset J) :
    ∑ j ∈ s, ‖inner ℂ (b j) ((flagOperator a T m - flagOperator a S m) (b j))‖ ≤
      blockDifference a T S m := by
  rw [flag_sub_eq]
  calc
    _ ≤ (∑ j ∈ s, ‖inner ℂ (b j) ((∑ i : Fin m, ∑ k : Fin m,
        inner ℂ (a i.val) ((T-S) (a k.val)) • rankOne ℂ (a i.val) (a k.val)) (b j))‖) +
        ∑ j ∈ s, ‖inner ℂ (b j)
          ((((lostMass a T m - lostMass a S m : ℝ) : ℂ) • rankOne ℂ (a m) (a m)) (b j))‖ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      simpa only [add_apply, inner_add_right] using norm_add_le _ _
    _ ≤ (∑ i : Fin m, ∑ k : Fin m, ‖inner ℂ (a i.val) ((T-S) (a k.val))‖) +
        |lostMass a T m - lostMass a S m| := by
      apply add_le_add
      · apply (finite_sum_bound b s Finset.univ _).trans
        apply Finset.sum_le_sum
        intro i _
        apply (finite_sum_bound b s Finset.univ _).trans
        apply Finset.sum_le_sum
        intro k _
        simpa only [a.orthonormal.norm_eq_one, mul_one] using
          finite_rankOne_bound b (a i.val) (a k.val) _ s
      · simpa only [a.orthonormal.norm_eq_one, mul_one, Complex.norm_real, Real.norm_eq_abs] using
          finite_rankOne_bound b (a m) (a m)
            ((lostMass a T m - lostMass a S m : ℝ) : ℂ) s
    _ = _ := rfl

theorem traceDistance_cutoff_bound (a : HilbertBasis ℕ ℂ E) {T S : E →L[ℂ] E}
    (hT : Density a T) (hS : Density a S) (m : ℕ) :
    traceDistance a T S ≤ ENNReal.ofReal
      (2 * Real.sqrt (lostMass a T m) + lostMass a T m +
       (2 * Real.sqrt (lostMass a S m) + lostMass a S m) + blockDifference a T S m) := by
  classical
  let D := T - S
  have hs : D.IsSymmetric := hT.1.isSymmetric.sub hS.1.isSymmetric
  have hc : IsCompactOperator D :=
    (compact_of_positive_finite_trace a hT.1 hT.2.summable).sub
      (compact_of_positive_finite_trace a hS.1 hS.2.summable)
  obtain ⟨J, b, e, he⟩ := exists_eigenbasis hc hs
  change positiveTrace a (CFC.abs D) ≤ _
  rw [trace_abs_eigenbasis a b hs e he, ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => norm_nonneg (e j))]
  apply ENNReal.ofReal_le_ofReal
  have heq (j : J) : ‖e j‖ = ‖inner ℂ (b j) (D (b j))‖ := by
    rw [he j, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one]
    simp
  simp only [heq]
  calc
    _ ≤ (∑ j ∈ s, ‖inner ℂ (b j) ((flagOperator a T m - T) (b j))‖) +
        (∑ j ∈ s, ‖inner ℂ (b j) ((flagOperator a S m - S) (b j))‖) +
        ∑ j ∈ s, ‖inner ℂ (b j) ((flagOperator a T m - flagOperator a S m) (b j))‖ := by
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      have hid : D = -(flagOperator a T m - T) + (flagOperator a S m - S) +
          (flagOperator a T m - flagOperator a S m) := by dsimp [D]; abel
      rw [hid]
      simp only [add_apply, neg_apply, inner_add_right, inner_neg_right]
      calc
        _ ≤ ‖-inner ℂ (b j) ((flagOperator a T m - T) (b j)) +
          inner ℂ (b j) ((flagOperator a S m - S) (b j))‖ + _ := norm_add_le _ _
        _ ≤ _ := by grw [norm_add_le]; rw [norm_neg]
    _ ≤ _ := add_le_add (add_le_add (finite_flag_difference_bound a b hT m s)
      (finite_flag_difference_bound a b hS m s)) (finite_flag_sub_bound a b T S m s)

end SFLean.Full.W.RESID216
