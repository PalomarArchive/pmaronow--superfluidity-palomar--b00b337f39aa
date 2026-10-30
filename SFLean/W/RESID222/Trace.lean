module

public import SFLean.W.RESID222.Convolution
public import SFLean.Full.Contrib.CC01.HalfTrace.Parseval
public import SFLean.W.CC01.OldLabel.Parseval

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID222
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.RESID222

theorem distinguishedCarrier_coe (g : Geometry) (r : ℝ) (n : ℕ) :
    (distinguishedCarrier g r n : Set (Scalar g (n+1))) =
      closure (Prod.fst '' distinguishedDomain g r n) := rfl

theorem distinguished_carrier_basis {p : Parameters} {n : ℕ} {W : Point → ℝ}
    {E : ℕ → ℝ} {v : ℕ → Jet p.geometry (n+1)}
    (hv : DistinguishedEigenfamily p n W E v) :
    ∃ e : HilbertBasis ℕ ℂ (distinguishedCarrier p.geometry (radius p) n),
      ∀ k, (e k : Scalar p.geometry (n+1)) = (v k).1 := by
  let S := distinguishedCarrier p.geometry (radius p) n
  let _ : IsClosed (S : Set (Scalar p.geometry (n+1))) := isClosed_closure
  let _ : CompleteSpace S := IsClosed.completeSpace_coe
  apply SFLean.Full.Contrib.CC01.HalfTrace.carrier_basis S _ hv.1
  apply SetLike.coe_injective
  change closure (Submodule.span ℂ (range (fun k => (v k).1)) :
    Set (Scalar p.geometry (n+1))) = (S : Set (Scalar p.geometry (n+1)))
  exact hv.2.1

theorem halfWeight_square {T : ℝ} (_hT : 0 < T) (a : ℝ) :
    Real.exp (-(T⁻¹/2)*a) ^ 2 = Real.exp (-a/T) := by
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

theorem trace_of_half_rows {p : Parameters} (hp : parametersValid p)
    {h : HeatKernelData p.geometry} (hpos : KernelPositivityStatement p.geometry h)
    {n : ℕ} {W : Point → ℝ} (hW : boundedField W)
    {E : ℕ → ℝ} {v : ℕ → Jet p.geometry (n+1)}
    (hv : DistinguishedEigenfamily p n W E v)
    (R : Config (n+1) → Scalar p.geometry (n+1))
    (hm : ∀ᵐ X ∂configLaw p.geometry (n+1),
      R X ∈ distinguishedCarrier p.geometry (radius p) n)
    (hc : ∀ k, ∀ᵐ X ∂configLaw p.geometry (n+1),
      inner ℂ (R X) (v k).1 =
        (Real.exp (-(p.T⁻¹/2)*E k) : ℂ) * (v k).1 X)
    (hd : ∀ᵐ X ∂configLaw p.geometry (n+1),
      oldLabelSplitDiagonal p h n W X = ‖R X‖ ^ 2) :
    distinguishedPartition p (n+1) W = SFLean.Full.Contrib.DEDUP12.oldLabelTrace p h n W := by
  obtain ⟨e, he⟩ := distinguished_carrier_basis hv
  have hcoeff (k : ℕ) : ∀ᵐ X ∂configLaw p.geometry (n+1),
      ‖inner ℂ (R X) (e k : Scalar p.geometry (n+1))‖ ^ 2 =
        Real.exp (-(p.T⁻¹/2)*E k) ^ 2 *
          ‖(e k : Scalar p.geometry (n+1)) X‖ ^ 2 := by
    filter_upwards [hc k] with X hX
    rw [he, hX, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  have htrace := CC01.OldLabel.row_norm_trace (configLaw p.geometry (n+1))
    (distinguishedCarrier p.geometry (radius p) n) e R
    (fun k => Real.exp (-(p.T⁻¹/2)*E k)) hm hcoeff
  rw [DEDUP12.distinguishedPartition_of_eigenbasis hW hv.1 hv.2.1 hv.2.2.1 hv.2.2.2,
    oldLabelTrace_eq_lintegral_diagonal p hp h hpos n W hW]
  calc
    _ = ∑' k, ENNReal.ofReal (Real.exp (-(p.T⁻¹/2)*E k) ^ 2) := by
      apply tsum_congr
      intro k
      rw [halfWeight_square hp.2.2.2.1]
    _ = ∫⁻ X, ENNReal.ofReal (‖R X‖ ^ 2) ∂configLaw p.geometry (n+1) := htrace.symm
    _ = _ := lintegral_congr_ae (hd.mono fun X hX => congrArg ENNReal.ofReal hX.symm)

theorem DistinguishedMinmaxTraceStatement_of_convolution
    (hb : DistinguishedBasisStatement)
    (ha : DistinguishedHalfRowActionStatement)
    (hc : DistinguishedHalfConvolutionStatement) :
    SFLean.Full.Contrib.DEDUP12.DistinguishedMinmaxTraceStatement := by
  intro htr p hp h hres hpos n hn W hW
  by_cases hunit : ∃ u ∈ formDomain p.geometry (radius p) (n+1) univ false, ‖u.1‖ = 1
  · obtain ⟨E, v, hv⟩ := hb p hp n hn hunit W hW
    obtain ⟨R, hR, hmem, hcoeff⟩ := ha htr p hp h hres hpos n hn W hW E v hv
    exact trace_of_half_rows hp hpos hW hv R hmem hcoeff
      (hc htr p hp h hres hpos n hn W hW R hR)
  · exact distinguishedMinmaxTrace_of_no_labelled_unit p hp h hres n W hW hunit

theorem DistinguishedMinmaxTraceStatement_of_residuals
    (hb : DistinguishedBasisStatement)
    (ha : DistinguishedHalfRowActionStatement)
    (hr : LabelledHalfRowsStatement) :
    SFLean.Full.Contrib.DEDUP12.DistinguishedMinmaxTraceStatement :=
  DistinguishedMinmaxTraceStatement_of_convolution hb ha
    (DistinguishedHalfConvolutionStatement_of_labelled_rows hr)

end SFLean.Full.W.RESID222
