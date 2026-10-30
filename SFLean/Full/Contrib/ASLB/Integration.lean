module

public import SFLean.Full.Contrib.ASLB.Leaves
public import SFLean.W.SLW028.BridgeFacts

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.ASLB
open SFLean.Full.Defs.Paths

attribute [local irreducible] killedKernel symmetrizedKernel

theorem weightedBridge_measurable (hb : BridgeMeasurableStatement)
    (hk : KernelMeasurableStatement) (N : ℕ) (L : Length) (a : ℝ) (u v : Duration) :
    Measurable (fun p : Configuration N L × Configuration N L =>
      symmetrizedKernel N L a v p.2 p.1 • survivingBridge N L a u p.1 p.2) :=
  SFLean.Full.W.SLW028.measurable_measure_smul
    ((hk N L a v).2.comp measurable_swap) (hb N L a u)

theorem rawSegment_lintegral (hb : BridgeMeasurableStatement)
    (hk : KernelMeasurableStatement) (N : ℕ) (L : Length) (a : ℝ) (u v : Duration)
    (F : ConfigurationPath N L → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x, F x ∂rawSegment N L a u v) =
      ∫⁻ X, ∫⁻ Y, symmetrizedKernel N L a v Y X *
        (∫⁻ x, F x ∂survivingBridge N L a u X Y) ∂torusLebesgue N L ∂torusLebesgue N L := by
  let : SFinite (torusLebesgue N L) := SFLean.Full.W.SLW028.sFinite_torusLebesgue N L
  have hw := weightedBridge_measurable hb hk N L a u v
  have hout := SFLean.Full.W.SLW028.measurable_bind_family (torusLebesgue N L) hw
  rw [rawSegment, Measure.lintegral_bind hout.aemeasurable hF.aemeasurable]
  apply lintegral_congr
  intro X
  rw [Measure.lintegral_bind (m := torusLebesgue N L)
    (μ := fun Y => symmetrizedKernel N L a v Y X • survivingBridge N L a u X Y)
      (hw.comp measurable_prodMk_left).aemeasurable hF.aemeasurable]
  apply lintegral_congr
  intro Y
  exact lintegral_smul_measure _ _

theorem bridge_endpoint_lintegral (he : BridgeEndpointStatement)
    (N : ℕ) (L : Length) (a : ℝ) (u : Duration) (X Y : Configuration N L)
    (f : Configuration N L → ℝ≥0∞) (terminal : Bool) :
    (∫⁻ x, f (x (if terminal then oneTime else zeroTime))
      ∂survivingBridge N L a u X Y) =
      killedKernel N L a u X Y * f (if terminal then Y else X) := by
  have hpoint : ∀ᵐ x ∂survivingBridge N L a u X Y,
      x (if terminal then oneTime else zeroTime) = (if terminal then Y else X) := by
    cases terminal
    · exact (he N L a u X Y).mono fun _ h => h.1
    · exact (he N L a u X Y).mono fun _ h => h.2
  rw [lintegral_congr_ae (hpoint.mono fun _ h => congrArg f h), lintegral_const]
  change f _ * (bridgeMeasure N L u X Y).restrict (survives N L a) univ = _
  rw [Measure.restrict_apply_univ]
  unfold bridgeMeasure killedKernel
  exact mul_comm _ _

theorem rawSegment_endpoint (hb : BridgeMeasurableStatement) (he : BridgeEndpointStatement)
    (hk : KernelMeasurableStatement) (hs : KernelSymmetryStatement)
    (hc : MixedConvolutionStatement) (N : ℕ) (L : Length) (a : ℝ) (u v : Duration)
    (terminal : Bool) :
    (rawSegment N L a u v).map (fun x => x (if terminal then oneTime else zeroTime)) =
      diagonalMeasure N L a (sumTime u v) := by
  let : SFinite (torusLebesgue N L) := SFLean.Full.W.SLW028.sFinite_torusLebesgue N L
  have hm : Measurable (fun X : Configuration N L =>
      symmetrizedKernel N L a (sumTime u v) X X) :=
    (hk N L a (sumTime u v)).2.comp (measurable_id.prodMk measurable_id)
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (ContinuousMap.measurable_eval
    (if terminal then oneTime else zeroTime)),
    rawSegment_lintegral hb hk N L a u v
      (fun x => f (x (if terminal then oneTime else zeroTime)))
      (hf.comp (ContinuousMap.measurable_eval (if terminal then oneTime else zeroTime)))]
  conv_lhs =>
    enter [2, X, 2, Y]
    rw [bridge_endpoint_lintegral he N L a u X Y f terminal]
  rw [diagonalMeasure, lintegral_withDensity_eq_lintegral_mul _ hm hf]
  have hprod (X : Configuration N L) : Measurable (fun Y =>
      killedKernel N L a u X Y * symmetrizedKernel N L a v Y X) :=
    ((hk N L a u).1.comp (measurable_const.prodMk measurable_id)).mul
      ((hk N L a v).2.comp (measurable_id.prodMk measurable_const))
  cases terminal
  · apply lintegral_congr
    intro X
    change (∫⁻ Y, symmetrizedKernel N L a v Y X *
      (killedKernel N L a u X Y * f X) ∂torusLebesgue N L) = _
    calc
      _ = ∫⁻ Y, (killedKernel N L a u X Y * symmetrizedKernel N L a v Y X) * f X
          ∂torusLebesgue N L := lintegral_congr fun Y => by ac_rfl
      _ = _ := by rw [lintegral_mul_const _ (hprod X), hc N L a u v X X]; rfl
  · have hmeas : Measurable (fun p : Configuration N L × Configuration N L =>
        symmetrizedKernel N L a v p.2 p.1 * (killedKernel N L a u p.1 p.2 * f p.2)) :=
      ((hk N L a v).2.comp measurable_swap).mul
        ((hk N L a u).1.mul (hf.comp measurable_snd))
    rw [lintegral_lintegral_swap hmeas.aemeasurable]
    apply lintegral_congr
    intro Y
    change (∫⁻ X, symmetrizedKernel N L a v Y X *
      (killedKernel N L a u X Y * f Y) ∂torusLebesgue N L) = _
    calc
      _ = ∫⁻ X, (killedKernel N L a u Y X * symmetrizedKernel N L a v X Y) * f Y
          ∂torusLebesgue N L := by
        apply lintegral_congr
        intro X
        rw [(hs N L a u X Y).1, (hs N L a v Y X).2]
        ac_rfl
      _ = _ := by rw [lintegral_mul_const _ (hprod Y), hc N L a u v Y Y]; rfl

end SFLean.Full.Contrib.ASLB
