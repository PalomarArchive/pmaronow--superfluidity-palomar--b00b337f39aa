module

public import SFLean.Full.Entropy.Mixture
public import SFLean.Full.Entropy.Vendor.TraceSpectral

@[expose] public section

namespace SFLean.Full.W.ENW014
noncomputable section

open SFLean.Full.Entropy SFLean.Full.Entropy.Vendor.QuantumTrace
open ContinuousLinearMap InnerProductSpace Filter
open scoped BigOperators ENNReal Topology ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def cutoff (a : HilbertBasis ℕ ℂ E) (n : ℕ) : E →L[ℂ] E :=
  basisApprox a (ContinuousLinearMap.id ℂ E) (Finset.range n)

theorem cutoff_apply_basis (a : HilbertBasis ℕ ℂ E) (n j : ℕ) :
    cutoff a n (a j) = if j < n then a j else 0 := by
  simpa [cutoff] using
    basisApprox_apply_basis a (ContinuousLinearMap.id ℂ E) (Finset.range n) j

theorem cutoff_eq_sum (a : HilbertBasis ℕ ℂ E) (n : ℕ) :
    cutoff a n = ∑ i : Fin n, rankOne ℂ (a i.val) (a i.val) := by
  simp only [cutoff, basisApprox, ContinuousLinearMap.id_apply]
  exact (Fin.sum_univ_eq_sum_range (fun i => rankOne ℂ (a i) (a i)) n).symm

theorem cutoff_adjoint (a : HilbertBasis ℕ ℂ E) (n : ℕ) :
    (cutoff a n).adjoint = cutoff a n := by
  rw [cutoff_eq_sum, map_sum]
  simp only [adjoint_rankOne]

theorem compression_eq (a : HilbertBasis ℕ ℂ E) (T : E →L[ℂ] E) (n : ℕ) :
    (cutoff a n).adjoint * T * cutoff a n =
      ∑ i : Fin n, ∑ j : Fin n, inner ℂ (a i.val) (T (a j.val)) •
        rankOne ℂ (a i.val) (a j.val) := by
  rw [cutoff_adjoint]
  ext x
  simp only [mul_apply_eq_comp, cutoff_eq_sum, sum_apply, rankOne_apply,
    map_sum, map_smul, inner_sum, inner_smul_right, Finset.sum_smul, smul_apply,
    smul_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]

theorem flag_eq (a : HilbertBasis ℕ ℂ E) (T : E →L[ℂ] E) (n : ℕ) :
    flagOperator a T n = (cutoff a n).adjoint * T * cutoff a n +
      (1 - ∑ i : Fin n, diagonal a T i.val) • rankOne ℂ (a n) (a n) := by
  rw [compression_eq]
  rfl

theorem cutoff_compact (a : HilbertBasis ℕ ℂ E) (n : ℕ) :
    IsCompactOperator (cutoff a n) :=
  basisApprox_isCompactOperator a (ContinuousLinearMap.id ℂ E) (Finset.range n)

theorem rankOne_compact (x y : E) : IsCompactOperator (rankOne ℂ x y) := by
  rw [rankOne_def']
  exact (isCompactOperator_of_locallyCompactSpace_rng (toSpanSingleton ℂ x)).comp_clm
    (innerSL ℂ y)

theorem hasSum_norm_sq_basis {I J : Type*} (a : HilbertBasis I ℂ E)
    (b : HilbertBasis J ℂ E) (S : E →L[ℂ] E) {t : ℝ}
    (h : HasSum (fun i => ‖S (a i)‖ ^ 2) t) :
    HasSum (fun j => ‖S (b j)‖ ^ 2) t := by
  have hp := isPositive_adjoint_comp_self S
  have he (x : E) : (inner ℂ x ((S.adjoint ∘L S) x)).re = ‖S x‖ ^ 2 := by
    rw [comp_apply, adjoint_inner_right]
    simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  simpa only [he] using hasSum_trace_basis a b hp (by simpa only [he] using h)

theorem finite_norm_product_le {J : Type*} (b : HilbertBasis J ℂ E)
    (U V : E →L[ℂ] E) {u v : ℝ}
    (hu : HasSum (fun j => ‖U (b j)‖ ^ 2) u)
    (hv : HasSum (fun j => ‖V (b j)‖ ^ 2) v) (s : Finset J) :
    ∑ j ∈ s, ‖U (b j)‖ * ‖V (b j)‖ ≤ Real.sqrt u * Real.sqrt v := by
  apply (Real.sum_mul_le_sqrt_mul_sqrt s _ _).trans
  apply mul_le_mul
  · exact Real.sqrt_le_sqrt (by
      simpa [hu.tsum_eq] using hu.summable.sum_le_tsum s (fun _ _ => sq_nonneg _))
  · exact Real.sqrt_le_sqrt (by
      simpa [hv.tsum_eq] using hv.summable.sum_le_tsum s (fun _ _ => sq_nonneg _))
  · exact Real.sqrt_nonneg _
  · exact Real.sqrt_nonneg _

theorem trace_abs_eigenbasis {J : Type*} (a : HilbertBasis ℕ ℂ E)
    (b : HilbertBasis J ℂ E) {D : E →L[ℂ] E} (hs : D.IsSymmetric)
    (e : J → ℂ) (he : ∀ j, D (b j) = e j • b j) :
    positiveTrace a (CFC.abs D) = ∑' j, ENNReal.ofReal ‖e j‖ := by
  have ha : (CFC.abs D).IsPositive := nonneg_iff_isPositive.mp (CFC.abs_nonneg D)
  change diagonalTrace a (CFC.abs D) = _
  rw [diagonalTrace_basis_independent a b ha]
  have hcf : CFC.abs D = cfc (fun z : ℂ => (‖z‖ : ℂ)) D := by
    rw [CFC.abs_eq_cfcₙ_coe_norm ℂ D hs.isSelfAdjoint.isStarNormal, cfcₙ_eq_cfc]
    rfl
  have happ (j : J) : CFC.abs D (b j) = (‖e j‖ : ℂ) • b j := by
    rw [hcf]
    exact cfc_apply_eigenvector hs (he j) _
      (Complex.continuous_ofReal.comp continuous_norm).continuousOn
  unfold diagonalTrace
  apply tsum_congr
  intro j
  rw [happ, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one]
  simp

theorem cutoff_sq_hasSum (a : HilbertBasis ℕ ℂ E) (S : E →L[ℂ] E) (n : ℕ) :
    HasSum (fun j => ‖(S * cutoff a n) (a j)‖ ^ 2)
      (∑ i : Fin n, ‖S (a i.val)‖ ^ 2) := by
  classical
  have hfin : HasSum (fun j => if j ∈ Finset.range n then ‖S (a j)‖ ^ 2 else 0)
      (∑ j ∈ Finset.range n, ‖S (a j)‖ ^ 2) := by
    have hh := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
      (f := fun j => if j ∈ Finset.range n then ‖S (a j)‖ ^ 2 else 0)
      (s := Finset.range n) (by intro j hj; simp [hj])
    convert hh using 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [if_pos hj]
  convert hfin using 1
  · ext j
    simp only [mul_apply_eq_comp, cutoff_apply_basis, Finset.mem_range]
    split_ifs <;> simp
  · exact Fin.sum_univ_eq_sum_range (fun j => ‖S (a j)‖ ^ 2) n

theorem remainder_sq_hasSum (a : HilbertBasis ℕ ℂ E) (S : E →L[ℂ] E)
    {t : ℝ} (h : HasSum (fun j => ‖S (a j)‖ ^ 2) t) (n : ℕ) :
    HasSum (fun j => ‖(S * (1 - cutoff a n)) (a j)‖ ^ 2)
      (t - ∑ i : Fin n, ‖S (a i.val)‖ ^ 2) := by
  convert h.sub (cutoff_sq_hasSum a S n) using 1
  ext j
  simp only [mul_apply_eq_comp, sub_apply, one_apply, cutoff_apply_basis]
  split_ifs <;> simp

def lostMass (a : HilbertBasis ℕ ℂ E) (T : E →L[ℂ] E) (n : ℕ) : ℝ :=
  1 - ∑ i : Fin n, diagonal a T i.val

theorem lostMass_nonneg (a : HilbertBasis ℕ ℂ E) {T : E →L[ℂ] E}
    (hT : Density a T) (n : ℕ) : 0 ≤ lostMass a T n := by
  apply sub_nonneg.mpr
  rw [Fin.sum_univ_eq_sum_range]
  have hn (j : ℕ) : 0 ≤ diagonal a T j := hT.1.re_inner_nonneg_right (a j)
  calc
    _ ≤ ∑' j, diagonal a T j := hT.2.summable.sum_le_tsum _ (fun j _ => hn j)
    _ = 1 := hT.2.tsum_eq

theorem lostMass_tendsto (a : HilbertBasis ℕ ℂ E) {T : E →L[ℂ] E}
    (hT : Density a T) : Tendsto (lostMass a T) atTop (𝓝 0) := by
  change Tendsto (fun n => 1 - ∑ i : Fin n, diagonal a T i.val) atTop (𝓝 0)
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub
    hT.2.tendsto_sum_nat
  simpa [lostMass, Fin.sum_univ_eq_sum_range] using h

theorem flag_positive (a : HilbertBasis ℕ ℂ E) {T : E →L[ℂ] E}
    (hT : Density a T) (n : ℕ) : (flagOperator a T n).IsPositive := by
  rw [flag_eq]
  apply IsPositive.add
  · exact hT.1.adjoint_conj (cutoff a n)
  · rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact (isPositive_rankOne_self (a n)).smul_of_nonneg
      (Complex.zero_le_real.mpr (lostMass_nonneg a hT n))

theorem flag_compact (a : HilbertBasis ℕ ℂ E) (T : E →L[ℂ] E) (n : ℕ) :
    IsCompactOperator (flagOperator a T n) := by
  rw [flag_eq]
  exact ((cutoff_compact a n).clm_comp ((cutoff a n).adjoint * T)).add
    ((rankOne_compact (a n) (a n)).smul _)

theorem rankOne_quadratic (x y : E) :
    (inner ℂ x (rankOne ℂ y y x)).re = ‖inner ℂ y x‖ ^ 2 := by
  rw [rankOne_apply, inner_smul_right, ← inner_conj_symm x y, Complex.mul_conj]
  simp [Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow]

theorem norm_sq_sub_le (x y : E) :
    |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ ‖x - y‖ * (‖x‖ + ‖y‖) := by
  calc
    _ = |‖x‖ - ‖y‖| * (‖x‖ + ‖y‖) := by
      rw [← abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y)), ← abs_mul]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le x y)
      (add_nonneg (norm_nonneg x) (norm_nonneg y))

theorem flag_difference_quadratic (a : HilbertBasis ℕ ℂ E) {T : E →L[ℂ] E}
    (hT : T.IsPositive) (n : ℕ) (x : E) :
    (inner ℂ x ((flagOperator a T n - T) x)).re =
      ‖(CFC.sqrt T * cutoff a n) x‖ ^ 2 - ‖CFC.sqrt T x‖ ^ 2 +
        lostMass a T n * ‖inner ℂ (a n) x‖ ^ 2 := by
  rw [flag_eq, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  simp only [sub_apply, add_apply, inner_sub_right, inner_add_right, Complex.sub_re,
    Complex.add_re, mul_apply_eq_comp, adjoint_inner_right, smul_apply,
    inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  rw [sqrt_inner_eq hT, sqrt_inner_eq hT, rankOne_quadratic]
  dsimp [lostMass]
  ring

theorem flag_difference_quadratic_bound (a : HilbertBasis ℕ ℂ E) {T : E →L[ℂ] E}
    (hT : Density a T) (n : ℕ) (x : E) :
    ‖inner ℂ x ((flagOperator a T n - T) x)‖ ≤
      ‖(CFC.sqrt T * (1 - cutoff a n)) x‖ *
        (‖(CFC.sqrt T * cutoff a n) x‖ + ‖CFC.sqrt T x‖) +
      lostMass a T n * ‖inner ℂ (a n) x‖ ^ 2 := by
  have hs : (flagOperator a T n - T).IsSymmetric :=
    (flag_positive a hT n).isSymmetric.sub hT.1.isSymmetric
  have hr : ‖inner ℂ x ((flagOperator a T n - T) x)‖ =
      |(inner ℂ x ((flagOperator a T n - T) x)).re| := by
    calc
      _ = ‖((inner ℂ x ((flagOperator a T n - T) x)).re : ℂ)‖ :=
        congrArg norm (hs.coe_re_inner_self_apply x).symm
      _ = _ := by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hr, flag_difference_quadratic a hT.1 n x]
  have hd : ‖(CFC.sqrt T * cutoff a n) x - CFC.sqrt T x‖ =
      ‖(CFC.sqrt T * (1 - cutoff a n)) x‖ := by
    rw [norm_sub_rev]
    simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self, map_sub]
  calc
    _ ≤ |‖(CFC.sqrt T * cutoff a n) x‖ ^ 2 - ‖CFC.sqrt T x‖ ^ 2| +
        |lostMass a T n * ‖inner ℂ (a n) x‖ ^ 2| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_of_nonneg (mul_nonneg (lostMass_nonneg a hT n) (sq_nonneg _))]
      exact add_le_add ((norm_sq_sub_le _ _).trans_eq (by rw [hd])) le_rfl

end
end SFLean.Full.W.ENW014
