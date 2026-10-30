module

public import SFLean.Full.Thermal.Sandwich.Trace
public import SFLean.W.ENW009.NormPower
public import SFLean.W.ENW009.TraceExpansion

@[expose] public section

noncomputable section

open scoped BigOperators ComplexConjugate Topology
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Entropy.Vendor.QuantumTrace

namespace SFLean.Full.W.SDX044

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {I J : Type*}

/-- The positive power trace agrees with its sum in any supplied eigenbasis. -/
theorem eigen_power_hasSum (a : HilbertBasis I ℂ H) (b : HilbertBasis J ℂ H)
    {T : H →L[ℂ] H} {v : J → ℝ} {r : ℝ} (hT : T.IsPositive)
    (he : Spectral b T v) (hr : 0 ≤ r) (ht : FinitePowerTrace a T r) :
    HasSum (fun i => v i ^ r) (powerTrace a T r) := by
  have hp : (CFC.rpow T r).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp CFC.rpow_nonneg
  have hd (i : J) : diagonal b (CFC.rpow T r) i = v i ^ r := by
    rw [diagonal, ENW009.rpow_apply_of_eigen hT (he.2 i) hr, inner_smul_right]
    simp [inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one]
  have hh : HasSum (diagonal b (CFC.rpow T r)) (powerTrace a T r) :=
    hasSum_trace_basis a b hp ht.hasSum
  change HasSum (fun i => diagonal b (CFC.rpow T r) i) _ at hh
  simpa only [hd] using hh

/-- Diagonalize a finite positive power trace and recover the original operator. -/
theorem exists_power_spectrum (a : HilbertBasis I ℂ H)
    {T : H →L[ℂ] H} {r : ℝ} (hT : T.IsPositive) (hr : 0 < r)
    (ht : FinitePowerTrace a T r) :
    ∃ (J : Type u) (b : HilbertBasis J ℂ H) (v : J → ℝ),
      Spectral b T v ∧ HasSum (fun i => v i ^ r) (powerTrace a T r) := by
  have hp : (CFC.rpow T r).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp CFC.rpow_nonneg
  obtain ⟨J, b, w, hw, hsum, he⟩ := exists_positive_eigenbasis a hp ht.hasSum
  have hi : CFC.rpow (CFC.rpow T r) (1 / r) = T := by
    change (T ^ r) ^ (1 / r) = T
    rw [CFC.rpow_rpow_of_exponent_nonneg T r (1 / r) hr.le (one_div_pos.mpr hr).le
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT), mul_one_div_cancel hr.ne']
    exact CFC.rpow_one T (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT)
  let v (i : J) : ℝ := w i ^ (1 / r)
  have hv (i : J) : v i ^ r = w i := by
    dsimp [v]
    rw [← Real.rpow_mul (hw i), one_div_mul_cancel hr.ne', Real.rpow_one]
  refine ⟨J, b, v, ⟨fun i => Real.rpow_nonneg (hw i) _, ?_⟩, ?_⟩
  · intro i
    rw [← hi]
    exact ENW009.rpow_apply_of_eigen hp (he i) (one_div_pos.mpr hr).le
  · simpa only [hv, powerTrace, trace] using hsum

/-- Finite power trace controls image norms in every basis for powers at least two. -/
theorem summable_norm_rpow (a : HilbertBasis I ℂ H) (b : HilbertBasis J ℂ H)
    {T : H →L[ℂ] H} {q : ℝ} (hT : T.IsPositive) (hq : 2 ≤ q)
    (ht : FinitePowerTrace a T q) : Summable (fun i => ‖T (b i)‖ ^ q) := by
  obtain ⟨K, c, v, he, _⟩ := exists_power_spectrum a hT (by linarith : 0 < q) ht
  have hp : (CFC.rpow T q).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp CFC.rpow_nonneg
  have hh : HasSum (diagonal b (CFC.rpow T q)) (powerTrace a T q) :=
    hasSum_trace_basis a b hp ht.hasSum
  exact hh.summable.of_nonneg_of_le (fun i => Real.rpow_nonneg (norm_nonneg _) _)
    (fun i => ENW009.norm_rpow_le_quadratic c hT he hq (b.orthonormal.norm_eq_one i))

/-- Scalar Holder gives an absolutely summable norm product in an eigenbasis. -/
theorem summable_eigen_norm_product (a : HilbertBasis I ℂ H)
    (b : HilbertBasis J ℂ H) {A B : H →L[ℂ] H} {u : J → ℝ} {p q : ℝ}
    (hA : A.IsPositive) (hB : B.IsPositive) (he : Spectral b A u)
    (hpq : ConjugateExponents p q) (hq : 2 ≤ q)
    (hAp : FinitePowerTrace a A p) (hBq : FinitePowerTrace a B q) :
    Summable (fun i => ‖A (b i)‖ * ‖B (b i)‖) := by
  have hc : p.HolderConjugate q :=
    { inv_add_inv_eq_inv := by simpa only [one_div, inv_one] using hpq.2.2
      left_pos := lt_trans zero_lt_one hpq.1
      right_pos := lt_trans zero_lt_one hpq.2.1 }
  have hu := (eigen_power_hasSum a b hA he (lt_trans zero_lt_one hpq.1).le hAp).summable
  have hv := summable_norm_rpow a b hB hq hBq
  have hh := Real.summable_mul_of_Lp_Lq_of_nonneg hc he.1 (fun i => norm_nonneg _) hu hv
  have hi (i : J) : ‖A (b i)‖ = u i := by
    rw [he.2 i, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (he.1 i), b.orthonormal.norm_eq_one, mul_one]
  simpa only [hi] using hh

/-- At least one conjugate exponent supports the norm-power estimate. -/
theorem exists_summable_norm_products (a : HilbertBasis I ℂ H)
    {A B : H →L[ℂ] H} {p q : ℝ} (hpq : ConjugateExponents p q)
    (hA : A.IsPositive) (hB : B.IsPositive)
    (hAp : FinitePowerTrace a A p) (hBq : FinitePowerTrace a B q) :
    ∃ (J : Type u) (c : HilbertBasis J ℂ H),
      Summable (fun i => ‖A (c i)‖ * ‖B (c i)‖) := by
  by_cases hq : 2 ≤ q
  · obtain ⟨J, c, v, he, _⟩ :=
      exists_power_spectrum a hA (lt_trans zero_lt_one hpq.1) hAp
    exact ⟨J, c, summable_eigen_norm_product a c hA hB he hpq hq hAp hBq⟩
  · have hp : 2 ≤ p := by
      have hq2 : q < 2 := lt_of_not_ge hq
      have hp0 : 0 < p := lt_trans zero_lt_one hpq.1
      have hq0 : 0 < q := lt_trans zero_lt_one hpq.2.1
      have hmul : p * q = p + q := by
        have he := hpq.2.2
        field_simp [hp0.ne', hq0.ne'] at he
        linarith
      by_contra h
      have hp2 : p < 2 := lt_of_not_ge h
      nlinarith [mul_pos (sub_pos.mpr hp2) (sub_pos.mpr hpq.2.1)]
    obtain ⟨J, c, v, he, _⟩ :=
      exists_power_spectrum a hB (lt_trans zero_lt_one hpq.2.1) hBq
    have hqp : ConjugateExponents q p :=
      ⟨hpq.2.1, hpq.1, by linarith [hpq.2.2]⟩
    refine ⟨J, c, ?_⟩
    simpa only [mul_comm] using
      summable_eigen_norm_product a c hB hA he hqp hp hBq hAp

/-- Product diagonals are summable and their trace has the assigned spectral expansion. -/
theorem PositiveProductTraceStatement_holds (a : HilbertBasis I ℂ H) :
    SFLean.Full.Thermal.Sandwich.PositiveProductTraceStatement a := by
  intro A B p q hpq hA hB hAp hBq b u hu _
  obtain ⟨J, c, hc⟩ := exists_summable_norm_products a hpq hA hB hAp hBq
  obtain ⟨hs, ha⟩ :=
    ENW009.trace_basis_of_summable_norms a c A B hA.isSymmetric hB.isSymmetric hc
  obtain ⟨_, hb⟩ :=
    ENW009.trace_basis_of_summable_norms b c A B hA.isSymmetric hB.isSymmetric hc
  refine ⟨hs, ha.trans (hb.symm.trans ?_)⟩
  apply tsum_congr
  intro i
  rw [ENW009.diagonal_product_eq b A B hA.isSymmetric, hu.2 i]
  simp only [inner_smul_left, Complex.conj_ofReal, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, diagonal]

end SFLean.Full.W.SDX044
