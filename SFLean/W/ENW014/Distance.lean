module

public import SFLean.W.ENW014.Projection

@[expose] public section

namespace SFLean.Full.W.ENW014
noncomputable section

open SFLean.Full.Entropy SFLean.Full.Entropy.Vendor.QuantumTrace
open ContinuousLinearMap InnerProductSpace Filter
open scoped BigOperators ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem finite_flag_difference_bound {J : Type*} (a : HilbertBasis ℕ ℂ E)
    (b : HilbertBasis J ℂ E) {T : E →L[ℂ] E} (hT : Density a T)
    (n : ℕ) (s : Finset J) :
    ∑ j ∈ s, ‖inner ℂ (b j) ((flagOperator a T n - T) (b j))‖ ≤
      2 * Real.sqrt (lostMass a T n) + lostMass a T n := by
  let S := CFC.sqrt T
  let P := cutoff a n
  let k := ∑ i : Fin n, diagonal a T i.val
  let δ := lostMass a T n
  have hδ : 0 ≤ δ := lostMass_nonneg a hT n
  have hk : k ≤ 1 := sub_nonneg.mp hδ
  have hroot : HasSum (fun j => ‖S (a j)‖ ^ 2) 1 := by
    have ht : HasSum (fun j => (inner ℂ (a j) (T (a j))).re) 1 := hT.2
    simpa only [sqrt_inner_eq hT.1] using ht
  have hkeepA : HasSum (fun j => ‖(S * P) (a j)‖ ^ 2) k := by
    simpa only [S, P, k, diagonal, ← sqrt_inner_eq hT.1] using cutoff_sq_hasSum a S n
  have htailA : HasSum (fun j => ‖(S * (1 - P)) (a j)‖ ^ 2) δ := by
    simpa only [S, P, δ, lostMass, diagonal, ← sqrt_inner_eq hT.1] using
      remainder_sq_hasSum a S hroot n
  have hfull := hasSum_norm_sq_basis a b S hroot
  have hkeep := hasSum_norm_sq_basis a b (S * P) hkeepA
  have htail := hasSum_norm_sq_basis a b (S * (1 - P)) htailA
  have hcross1 : ∑ j ∈ s, ‖(S * (1 - P)) (b j)‖ * ‖(S * P) (b j)‖ ≤
      Real.sqrt δ := by
    calc
      _ ≤ Real.sqrt δ * Real.sqrt k := finite_norm_product_le b _ _ htail hkeep s
      _ ≤ Real.sqrt δ * 1 := mul_le_mul_of_nonneg_left
        (by simpa using Real.sqrt_le_sqrt hk) (Real.sqrt_nonneg δ)
      _ = _ := mul_one _
  have hcross2 : ∑ j ∈ s, ‖(S * (1 - P)) (b j)‖ * ‖S (b j)‖ ≤
      Real.sqrt δ := by
    simpa using finite_norm_product_le b _ _ htail hfull s
  have hflag : ∑ j ∈ s, ‖inner ℂ (a n) (b j)‖ ^ 2 ≤ 1 := by
    calc
      _ = ∑ j ∈ s, ‖inner ℂ (b j) (a n)‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro j _
        rw [norm_inner_symm]
      _ ≤ ‖a n‖ ^ 2 := b.orthonormal.sum_inner_products_le (a n)
      _ = 1 := by rw [a.orthonormal.norm_eq_one]; norm_num
  calc
    _ ≤ ∑ j ∈ s, (‖(S * (1 - P)) (b j)‖ * (‖(S * P) (b j)‖ + ‖S (b j)‖) +
        δ * ‖inner ℂ (a n) (b j)‖ ^ 2) :=
      Finset.sum_le_sum (fun j _ => flag_difference_quadratic_bound a hT n (b j))
    _ = (∑ j ∈ s, ‖(S * (1 - P)) (b j)‖ * ‖(S * P) (b j)‖) +
        (∑ j ∈ s, ‖(S * (1 - P)) (b j)‖ * ‖S (b j)‖) +
        δ * (∑ j ∈ s, ‖inner ℂ (a n) (b j)‖ ^ 2) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ Real.sqrt δ + Real.sqrt δ + δ * 1 :=
      add_le_add (add_le_add hcross1 hcross2) (mul_le_mul_of_nonneg_left hflag hδ)
    _ = _ := by ring

theorem flagged_trace_distance_bound (a : HilbertBasis ℕ ℂ E)
    {T : E →L[ℂ] E} (hT : Density a T) (n : ℕ) :
    traceDistance a (flagOperator a T n) T ≤
      ENNReal.ofReal (2 * Real.sqrt (lostMass a T n) + lostMass a T n) := by
  classical
  let D := flagOperator a T n - T
  have hs : D.IsSymmetric := (flag_positive a hT n).isSymmetric.sub hT.1.isSymmetric
  have hc : IsCompactOperator D := (flag_compact a T n).sub
    (compact_of_positive_finite_trace a hT.1 hT.2.summable)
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
  simpa only [heq] using finite_flag_difference_bound a b hT n s

theorem FlaggedTraceDistanceStatement_holds (a : HilbertBasis ℕ ℂ E) :
    SFLean.Full.Entropy.FlaggedTraceDistanceStatement a := by
  intro T hT
  have hδ := lostMass_tendsto a hT
  have hroot : Tendsto (fun n => Real.sqrt (lostMass a T n)) atTop (𝓝 0) := by
    convert Real.continuous_sqrt.continuousAt.tendsto.comp hδ using 1
    · rfl
    · norm_num
  have hbound : Tendsto (fun n => 2 * Real.sqrt (lostMass a T n) + lostMass a T n)
      atTop (𝓝 0) := by
    simpa using (hroot.const_mul 2).add hδ
  have he : Tendsto (fun n => ENNReal.ofReal
      (2 * Real.sqrt (lostMass a T n) + lostMass a T n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hbound
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun _ => bot_le) (fun n => flagged_trace_distance_bound a hT n)

end
end SFLean.Full.W.ENW014
