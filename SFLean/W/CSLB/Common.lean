module

public import SFLean.Full.Contrib.CSLB.Common

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.CSLB
open SFLean.Full.Contrib.CSLB

theorem PermutationConvolutionStatement_holds : PermutationConvolutionStatement := by
  intro E _ μ I _ ρ c k l m hk hl hc X Z
  classical
  have hm (i : I) : Measurable (fun Y => k X Y * l Y (ρ i Z)) :=
    (hk.comp (measurable_const.prodMk measurable_id)).mul
      (hl.comp (measurable_id.prodMk measurable_const))
  have hexpand (Y : E) :
      k X Y * (c * ∑ i, l Y (ρ i Z)) = c * ∑ i, k X Y * l Y (ρ i Z) := by
    rw [← mul_assoc, mul_comm _ c, mul_assoc, Finset.mul_sum]
  simp_rw [hexpand]
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hm i),
    lintegral_finsetSum _ (fun i _ => hm i)]
  simp_rw [hc]

theorem EndpointIntegrationStatement_holds : EndpointIntegrationStatement := by
  intro E P _ _ μ _ ev b k s d hev hb hk hs hd he hm hks hss hc i
  have hw : Measurable (fun p : E × E => s p.2 p.1 • b p.1 p.2) :=
    SFLean.Full.W.SLW028.measurable_measure_smul (hs.comp measurable_swap) hb
  have hout := SFLean.Full.W.SLW028.measurable_bind_family μ hw
  have hraw (F : P → ℝ≥0∞) (hF : Measurable F) :
      (∫⁻ x, F x ∂segment μ b s) = ∫⁻ X, ∫⁻ Y, s Y X * (∫⁻ x, F x ∂b X Y) ∂μ ∂μ := by
    rw [SFLean.Full.Contrib.CSLB.segment, Measure.lintegral_bind hout.aemeasurable hF.aemeasurable]
    apply lintegral_congr
    intro X
    rw [Measure.lintegral_bind (m := μ) (μ := fun Y => s Y X • b X Y)
      (hw.comp measurable_prodMk_left).aemeasurable hF.aemeasurable]
    exact lintegral_congr fun Y => lintegral_smul_measure _ _
  have hbridge (f : E → ℝ≥0∞) (X Y : E) :
      (∫⁻ x, f (ev i x) ∂b X Y) = k X Y * f (if i then Y else X) := by
    have hp : ∀ᵐ x ∂b X Y, ev i x = (if i then Y else X) := by
      cases i
      · exact (he X Y).mono fun _ h => h.1
      · exact (he X Y).mono fun _ h => h.2
    rw [lintegral_congr_ae (hp.mono fun _ h => congrArg f h), lintegral_const, hm, mul_comm]
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (hev i), hraw (fun x => f (ev i x)) (hf.comp (hev i)),
    lintegral_withDensity_eq_lintegral_mul _ hd hf]
  conv_lhs =>
    enter [2, X, 2, Y]
    rw [hbridge]
  have hprod (X : E) : Measurable (fun Y => k X Y * s Y X) :=
    (hk.comp (measurable_const.prodMk measurable_id)).mul
      (hs.comp (measurable_id.prodMk measurable_const))
  cases i
  · apply lintegral_congr
    intro X
    change (∫⁻ Y, s Y X * (k X Y * f X) ∂μ) = _
    calc
      _ = ∫⁻ Y, (k X Y * s Y X) * f X ∂μ := lintegral_congr fun Y => by ac_rfl
      _ = _ := by rw [lintegral_mul_const _ (hprod X), hc]; rfl
  · have hmeas : Measurable (fun p : E × E => s p.2 p.1 * (k p.1 p.2 * f p.2)) :=
      (hs.comp measurable_swap).mul (hk.mul (hf.comp measurable_snd))
    rw [lintegral_lintegral_swap hmeas.aemeasurable]
    apply lintegral_congr
    intro Y
    change (∫⁻ X, s Y X * (k X Y * f Y) ∂μ) = _
    calc
      _ = ∫⁻ X, (k Y X * s X Y) * f Y ∂μ := by
        apply lintegral_congr
        intro X
        rw [hks X Y, hss Y X]
        ac_rfl
      _ = _ := by rw [lintegral_mul_const _ (hprod Y), hc]; rfl

end SFLean.Full.W.CSLB
