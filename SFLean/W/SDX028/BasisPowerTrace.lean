module

public import SFLean.Full.Thermal.Sandwich.Majorization
public import SFLean.Full.Entropy.Vendor.TraceSpectral

@[expose] public section

noncomputable section

open scoped BigOperators Topology
open SFLean.Full.Thermal.Sandwich

namespace SFLean.Full.W.SDX028

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Functional powers preserve a supplied eigenvector. -/
theorem rpow_apply_eigenvector {T : H →L[ℂ] H} (hT : T.IsPositive)
    {f : H} {x q : ℝ} (he : T f = (x : ℂ) • f) (hq : 0 ≤ q) :
    CFC.rpow T q f = ((x ^ q : ℝ) : ℂ) • f := by
  rw [show CFC.rpow T q = cfc (fun t : ℝ => t ^ q) T from
    CFC.rpow_eq_cfc_real (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT),
    cfc_real_eq_complex _ hT.isSelfAdjoint]
  have hc : Continuous (fun z : ℂ => ((z.re ^ q : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((Real.continuous_rpow_const hq).comp Complex.continuous_re)
  simpa only [Complex.ofReal_re] using
    SFLean.Full.Entropy.Vendor.QuantumTrace.cfc_apply_eigenvector
      hT.isSymmetric he _ hc.continuousOn

/-- A summable power spectrum gives the power diagonal sum in every Hilbert basis. -/
theorem hasSum_power_diagonal {J : Type*}
    (a : HilbertBasis I ℂ H) (b : HilbertBasis J ℂ H)
    {T : H →L[ℂ] H} (hT : T.IsPositive) {x : J → ℝ}
    (he : ∀ i, T (b i) = (x i : ℂ) • b i) {q : ℝ} (hq : 0 ≤ q)
    (hs : Summable (fun i => x i ^ q)) :
    HasSum (diagonal a (CFC.rpow T q)) (∑' i, x i ^ q) := by
  have hd (i : J) : diagonal b (CFC.rpow T q) i = x i ^ q := by
    rw [diagonal, rpow_apply_eigenvector hT (he i) hq, inner_smul_right]
    simp [inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one]
  have hb : HasSum (diagonal b (CFC.rpow T q)) (∑' i, x i ^ q) := by
    simpa only [show diagonal b (CFC.rpow T q) = (fun i => x i ^ q) from funext hd]
      using hs.hasSum
  have hp : (CFC.rpow T q).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp CFC.rpow_nonneg
  exact SFLean.Full.Entropy.Vendor.QuantumTrace.hasSum_trace_basis b a hp hb

/-- The summable scalar spectrum computes the finite CFC power trace. -/
theorem BasisPowerTraceStatement_holds (a : HilbertBasis I ℂ H) :
    SFLean.Full.Thermal.Sandwich.BasisPowerTraceStatement a := by
  intro T b x hT hx q hq hs
  have hh := hasSum_power_diagonal a b hT hx.2.2 hq.le hs
  exact ⟨hh.summable, hh.tsum_eq⟩

end SFLean.Full.W.SDX028
