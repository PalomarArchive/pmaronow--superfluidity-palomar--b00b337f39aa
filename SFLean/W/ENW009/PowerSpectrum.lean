module

public import SFLean.Full.Entropy.Holder
public import SFLean.Full.Entropy.Vendor.TraceSpectral

@[expose] public section

namespace SFLean.Full.W.ENW009

universe u
noncomputable section
open scoped BigOperators ComplexConjugate Topology
open SFLean.Full.Entropy
open SFLean.Full.Entropy.Vendor.QuantumTrace

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {I : Type*}

theorem rpow_apply_of_eigen {T : E →L[ℂ] E} (hT : T.IsPositive)
    {x : E} {v r : ℝ} (he : T x = (v : ℂ) • x) (hr : 0 ≤ r) :
    CFC.rpow T r x = ((v ^ r : ℝ) : ℂ) • x := by
  have hc : CFC.rpow T r = cfc (fun t : ℝ => t ^ r) T :=
    CFC.rpow_eq_cfc_real (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT)
  rw [hc, cfc_real_eq_complex _ hT.isSymmetric.isSelfAdjoint]
  have hf : Continuous (fun z : ℂ => ((z.re ^ r : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((Real.continuous_rpow_const hr).comp Complex.continuous_re)
  simpa only [Complex.ofReal_re] using
    cfc_apply_eigenvector hT.isSymmetric he _ hf.continuousOn

theorem summable_eigen_power (a : HilbertBasis ℕ ℂ E) (b : HilbertBasis I ℂ E)
    {T : E →L[ℂ] E} {v : I → ℝ} {r : ℝ} (hT : T.IsPositive)
    (he : Spectral b T v) (hr : 0 ≤ r) (ht : FinitePowerTrace a T r) :
    HasSum (fun i => v i ^ r) (trace a (CFC.rpow T r)) := by
  have hp : (CFC.rpow T r).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp CFC.rpow_nonneg
  have hd (i : I) : diagonal b (CFC.rpow T r) i = v i ^ r := by
    rw [diagonal, rpow_apply_of_eigen hT (he.2 i) hr, inner_smul_right]
    simp [inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one]
  have hh : HasSum (diagonal b (CFC.rpow T r)) (trace a (CFC.rpow T r)) :=
    hasSum_trace_basis a b hp ht.hasSum
  change HasSum (fun i => diagonal b (CFC.rpow T r) i) _ at hh
  simpa only [hd] using hh

theorem exists_power_spectrum (a : HilbertBasis ℕ ℂ E)
    {T : E →L[ℂ] E} {r : ℝ} (hT : T.IsPositive) (hr : 0 < r)
    (ht : FinitePowerTrace a T r) :
    ∃ (J : Type u) (b : HilbertBasis J ℂ E) (v : J → ℝ),
      Spectral b T v ∧ HasSum (fun i => v i ^ r) (trace a (CFC.rpow T r)) := by
  have hp : (CFC.rpow T r).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp CFC.rpow_nonneg
  obtain ⟨J, b, w, hw, hsum, he⟩ := exists_positive_eigenbasis a hp ht.hasSum
  have hi : CFC.rpow (CFC.rpow T r) (1 / r) = T := by
    have heq : CFC.rpow (CFC.rpow T r) (1 / r) = CFC.rpow T (r * (1 / r)) :=
      CFC.rpow_rpow_of_exponent_nonneg T r (1 / r) hr.le (by positivity)
        (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT)
    rw [heq, mul_one_div_cancel hr.ne']
    exact CFC.rpow_one T (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT)
  let v (i : J) : ℝ := w i ^ (1 / r)
  have hv (i : J) : v i ^ r = w i := by
    dsimp [v]
    rw [← Real.rpow_mul (hw i), one_div_mul_cancel hr.ne', Real.rpow_one]
  refine ⟨J, b, v, ⟨fun i => Real.rpow_nonneg (hw i) _, ?_⟩, ?_⟩
  · intro i
    rw [← hi]
    exact rpow_apply_of_eigen hp (he i) (by positivity)
  · simpa only [hv, trace] using hsum

end
end SFLean.Full.W.ENW009
