module

public import SFLean.Full.Thermal.Sandwich.Trace
public import SFLean.W.ENW009.NormPower

@[expose] public section

noncomputable section
open scoped BigOperators
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Entropy.Vendor.QuantumTrace

namespace SFLean.Full.W.SDX027

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {I J : Type*}

/-- A finite positive power trace yields a spectral basis with an arbitrary index type. -/
theorem exists_power_spectrum (a : HilbertBasis I ℂ E)
    {T : E →L[ℂ] E} {r : ℝ} (hT : T.IsPositive) (hr : 0 < r)
    (ht : FinitePowerTrace a T r) :
    ∃ (K : Type u) (b : HilbertBasis K ℂ E) (v : K → ℝ),
      Spectral b T v ∧ HasSum (fun i => v i ^ r) (trace a (CFC.rpow T r)) := by
  have hp : (CFC.rpow T r).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp CFC.rpow_nonneg
  obtain ⟨K, b, w, hw, hsum, he⟩ := exists_positive_eigenbasis a hp ht.hasSum
  have hi : CFC.rpow (CFC.rpow T r) (1 / r) = T := by
    have heq : CFC.rpow (CFC.rpow T r) (1 / r) = CFC.rpow T (r * (1 / r)) :=
      CFC.rpow_rpow_of_exponent_nonneg T r (1 / r) hr.le (by positivity)
        (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT)
    rw [heq, mul_one_div_cancel hr.ne']
    exact CFC.rpow_one T (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT)
  let v (i : K) : ℝ := w i ^ (1 / r)
  have hv (i : K) : v i ^ r = w i := by
    dsimp [v]
    rw [← Real.rpow_mul (hw i), one_div_mul_cancel hr.ne', Real.rpow_one]
  refine ⟨K, b, v, ⟨fun i => Real.rpow_nonneg (hw i) _, ?_⟩, ?_⟩
  · intro i
    rw [← hi]
    exact SFLean.Full.W.ENW009.rpow_apply_of_eigen hp (he i) (by positivity)
  · simpa only [hv, trace] using hsum

theorem summable_eigen_power (a : HilbertBasis I ℂ E) (b : HilbertBasis J ℂ E)
    {T : E →L[ℂ] E} {v : J → ℝ} {r : ℝ} (hT : T.IsPositive)
    (he : Spectral b T v) (hr : 0 ≤ r) (ht : FinitePowerTrace a T r) :
    Summable (fun i => v i ^ r) := by
  have hp : (CFC.rpow T r).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp CFC.rpow_nonneg
  have hd (i : J) : diagonal b (CFC.rpow T r) i = v i ^ r := by
    rw [diagonal, SFLean.Full.W.ENW009.rpow_apply_of_eigen hT (he.2 i) hr,
      inner_smul_right]
    simp [inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one]
  have hh : HasSum (diagonal b (CFC.rpow T r)) (trace a (CFC.rpow T r)) :=
    hasSum_trace_basis a b hp ht.hasSum
  simpa only [show diagonal b (CFC.rpow T r) = (fun i => v i ^ r) from funext hd]
    using hh.summable

theorem summable_norm_rpow (a : HilbertBasis I ℂ E) (b : HilbertBasis J ℂ E)
    {T : E →L[ℂ] E} {q : ℝ} (hT : T.IsPositive) (hq : 2 ≤ q)
    (ht : FinitePowerTrace a T q) : Summable (fun i => ‖T (b i)‖ ^ q) := by
  obtain ⟨K, c, v, he, _⟩ := exists_power_spectrum a hT (by linarith : 0 < q) ht
  have hp : (CFC.rpow T q).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp CFC.rpow_nonneg
  have hh : HasSum (diagonal b (CFC.rpow T q)) (trace a (CFC.rpow T q)) :=
    hasSum_trace_basis a b hp ht.hasSum
  exact hh.summable.of_nonneg_of_le (fun i => Real.rpow_nonneg (norm_nonneg _) _)
    (fun i => SFLean.Full.W.ENW009.norm_rpow_le_quadratic c hT he hq
      (b.orthonormal.norm_eq_one i))

theorem summable_eigen_norm_product (a : HilbertBasis I ℂ E)
    (b : HilbertBasis J ℂ E) {U V : E →L[ℂ] E} {v : J → ℝ} {p q : ℝ}
    (hU : U.IsPositive) (hV : V.IsPositive) (he : Spectral b U v)
    (hpq : ConjugateExponents p q) (hq : 2 ≤ q)
    (hUp : FinitePowerTrace a U p) (hVq : FinitePowerTrace a V q) :
    Summable (fun i => ‖U (b i)‖ * ‖V (b i)‖) := by
  have hc : p.HolderConjugate q :=
    { inv_add_inv_eq_inv := by simpa only [one_div, inv_one] using hpq.2.2
      left_pos := lt_trans zero_lt_one hpq.1
      right_pos := lt_trans zero_lt_one hpq.2.1 }
  have hu := summable_eigen_power a b hU he (lt_trans zero_lt_one hpq.1).le hUp
  have hv := summable_norm_rpow a b hV hq hVq
  have hh := Real.summable_mul_of_Lp_Lq_of_nonneg hc he.1 (fun i => norm_nonneg _) hu hv
  have hi (i : J) : ‖U (b i)‖ = v i := by
    rw [he.2 i, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (he.1 i), b.orthonormal.norm_eq_one, mul_one]
  simpa only [hi] using hh

/-- Conjugate finite power traces supply an absolutely summable basis expansion. -/
theorem exists_summable_norm_products (a : HilbertBasis I ℂ E)
    {A T : E →L[ℂ] E} {p q : ℝ} (hpq : ConjugateExponents p q)
    (hA : A.IsPositive) (hT : T.IsPositive)
    (hAp : FinitePowerTrace a A p) (hTq : FinitePowerTrace a T q) :
    ∃ (K : Type u) (c : HilbertBasis K ℂ E),
      Summable (fun i => ‖A (c i)‖ * ‖T (c i)‖) := by
  by_cases hq : 2 ≤ q
  · obtain ⟨K, c, v, he, _⟩ :=
      exists_power_spectrum a hA (lt_trans zero_lt_one hpq.1) hAp
    exact ⟨K, c, summable_eigen_norm_product a c hA hT he hpq hq hAp hTq⟩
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
    obtain ⟨K, c, v, he, _⟩ :=
      exists_power_spectrum a hT (lt_trans zero_lt_one hpq.2.1) hTq
    have hqp : ConjugateExponents q p :=
      ⟨hpq.2.1, hpq.1, by linarith [hpq.2.2]⟩
    refine ⟨K, c, ?_⟩
    simpa only [mul_comm] using
      summable_eigen_norm_product a c hT hA he hqp hp hTq hAp

end SFLean.Full.W.SDX027
