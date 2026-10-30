module

public import SFLean.W.ENW009.PowerSpectrum
public import Mathlib.Analysis.Convex.Jensen

@[expose] public section

namespace SFLean.Full.W.ENW009

noncomputable section
open scoped BigOperators ComplexConjugate Topology
open SFLean.Full.Entropy
open SFLean.Full.Entropy.Vendor.QuantumTrace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {I J : Type*}

omit [CompleteSpace E] in
theorem norm_sq_spectral_hasSum (b : HilbertBasis I ℂ E)
    {T : E →L[ℂ] E} {v : I → ℝ} (hT : T.IsPositive)
    (he : Spectral b T v) (x : E) :
    HasSum (fun i => v i ^ 2 * ‖inner ℂ (b i) x‖ ^ 2) (‖T x‖ ^ 2) := by
  have he2 (i : I) : (T * T) (b i) = ((v i ^ 2 : ℝ) : ℂ) • b i := by
    simp only [mul_apply_eq_comp, he.2, map_smul, smul_smul, pow_two, Complex.ofReal_mul]
  have hx : (inner ℂ x ((T * T) x)).re = ‖T x‖ ^ 2 := by
    calc
      _ = (inner ℂ (T x) (T x)).re :=
        congrArg Complex.re (hT.isSymmetric x (T x)).symm
      _ = _ := by simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  exact hx ▸ hasSum_quadratic_eigenbasis b (T * T) (fun i => v i ^ 2) he2 x

theorem norm_rpow_le_quadratic (b : HilbertBasis I ℂ E)
    {T : E →L[ℂ] E} {v : I → ℝ} {q : ℝ} (hT : T.IsPositive)
    (he : Spectral b T v) (hq : 2 ≤ q) {x : E} (hx : ‖x‖ = 1) :
    ‖T x‖ ^ q ≤ (inner ℂ x (CFC.rpow T q x)).re := by
  classical
  let w (i : I) := ‖inner ℂ (b i) x‖ ^ 2
  have hw : HasSum w 1 := by simpa only [hx, one_pow] using basis_hasSum_norm_sq b x
  have hp : 1 ≤ q / 2 := by linarith
  have hp0 : 0 < q / 2 := by linarith
  have hi (i : I) : (v i ^ 2) ^ (q / 2) = v i ^ q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (he.1 i)]
    congr 1
    ring
  have hf : HasSum (fun i => w i * (v i ^ 2)) (‖T x‖ ^ 2) := by
    simpa only [mul_comm, w] using norm_sq_spectral_hasSum b hT he x
  have hg : HasSum (fun i => w i * (v i ^ q))
      (inner ℂ x (CFC.rpow T q x)).re := by
    simpa only [mul_comm, w] using hasSum_quadratic_eigenbasis b (CFC.rpow T q)
      (fun i => v i ^ q) (fun i => rpow_apply_of_eigen hT (he.2 i) (by linarith)) x
  have hj (s : Finset I) :
      (∑ i ∈ s, w i * (v i ^ 2)) ^ (q / 2) ≤ ∑ i ∈ s, w i * (v i ^ q) := by
    have hle : ∑ i ∈ s, w i ≤ 1 := by
      calc
        _ ≤ ∑' i, w i := hw.summable.sum_le_tsum s (fun _ _ => sq_nonneg _)
        _ = 1 := hw.tsum_eq
    have h := (convexOn_rpow hp).map_add_sum_le (t := s) (w := w)
      (p := fun i => v i ^ 2) (v := 1 - ∑ i ∈ s, w i) (q := 0)
      (fun i _ => sq_nonneg _) (by ring)
      (fun i _ => by simpa only [Set.mem_Ici] using sq_nonneg (v i))
      (sub_nonneg.mpr hle) (by simp)
    simpa only [smul_eq_mul, mul_zero, zero_add, Real.zero_rpow hp0.ne', hi, add_zero] using h
  have hlim := (Real.continuous_rpow_const hp0.le).tendsto (‖T x‖ ^ 2) |>.comp hf
  have h := le_of_tendsto_of_tendsto hlim hg (Filter.Eventually.of_forall hj)
  have heq : (‖T x‖ ^ 2) ^ (q / 2) = ‖T x‖ ^ q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    ring
  rwa [heq] at h

theorem summable_norm_rpow (a : HilbertBasis ℕ ℂ E) (b : HilbertBasis J ℂ E)
    {T : E →L[ℂ] E} {q : ℝ} (hT : T.IsPositive) (hq : 2 ≤ q)
    (ht : FinitePowerTrace a T q) : Summable (fun i => ‖T (b i)‖ ^ q) := by
  obtain ⟨I, c, v, he, _⟩ := exists_power_spectrum a hT (by linarith : 0 < q) ht
  have hp : (CFC.rpow T q).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp CFC.rpow_nonneg
  have hh : HasSum (diagonal b (CFC.rpow T q)) (trace a (CFC.rpow T q)) :=
    hasSum_trace_basis a b hp ht.hasSum
  exact hh.summable.of_nonneg_of_le (fun i => Real.rpow_nonneg (norm_nonneg _) _)
    (fun i => norm_rpow_le_quadratic c hT he hq (b.orthonormal.norm_eq_one i))

theorem summable_eigen_norm_product (a : HilbertBasis ℕ ℂ E)
    (b : HilbertBasis I ℂ E) {U V : E →L[ℂ] E} {u : I → ℝ} {p q : ℝ}
    (hU : U.IsPositive) (hV : V.IsPositive) (he : Spectral b U u)
    (hpq : ConjugateExponents p q) (hq : 2 ≤ q)
    (hUp : FinitePowerTrace a U p) (hVq : FinitePowerTrace a V q) :
    Summable (fun i => ‖U (b i)‖ * ‖V (b i)‖) := by
  have hc : p.HolderConjugate q :=
    { inv_add_inv_eq_inv := by simpa only [one_div, inv_one] using hpq.2.2
      left_pos := lt_trans zero_lt_one hpq.1
      right_pos := lt_trans zero_lt_one hpq.2.1 }
  have hu := (summable_eigen_power a b hU he (lt_trans zero_lt_one hpq.1).le hUp).summable
  have hv := summable_norm_rpow a b hV hq hVq
  have hh := Real.summable_mul_of_Lp_Lq_of_nonneg hc he.1 (fun i => norm_nonneg _) hu hv
  have hi (i : I) : ‖U (b i)‖ = u i := by
    rw [he.2 i, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (he.1 i), b.orthonormal.norm_eq_one, mul_one]
  simpa only [hi] using hh

end
end SFLean.Full.W.ENW009
