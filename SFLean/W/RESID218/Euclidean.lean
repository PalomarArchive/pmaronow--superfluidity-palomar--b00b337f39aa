module

public import SFLean.W.AFD09.Symmetric
public import SFLean.W.AMM25.Native

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.RESID218
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab
open SFLean.Full.W.AFD09

theorem euclidean_cut (N : ℕ) (L : Length) (r : ℝ) (s t : Duration)
    (W : R3 → ℝ) (hm : Measurable W) (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1)
    (F : Start N → ℝ≥0∞) (hF : Measurable F) (X Z : Start N) :
    (∫⁻ x, F (x (prefixTime s t oneTime)) * bridgeWeight N L r (addDuration s t) W x
      ∂euclideanBridge N (addDuration s t) X Z) =
    ∫⁻ Y, F Y * euclideanField N L r s W X Y * euclideanField N L r t W Y Z
      ∂configurationLebesgue N := by
  let G : Start N × (Path N × Path N) → ℝ≥0∞ :=
    fun p => F p.1 * (bridgeWeight N L r s W p.2.1 * bridgeWeight N L r t W p.2.2)
  let K := fun Y => ((euclideanBridge N s X Y).prod
    (euclideanBridge N t Y Z)).map (Prod.mk Y)
  have hs := measurable_bridgeWeight N L r s W hm hW
  have ht := measurable_bridgeWeight N L r t W hm hW
  have hG : Measurable G := (hF.comp measurable_fst).mul
    ((hs.comp measurable_snd.fst).mul (ht.comp measurable_snd.snd))
  have hK : Measurable K := SFLean.Full.W.PATH012.measurable_family_attach
    (SFLean.Full.W.PATH012.measurable_family_prod
      (SFLean.Full.W.PATH024.measurable_euclideanBridge N s).of_uncurry_left
      (SFLean.Full.W.PATH024.measurable_euclideanBridge N t).of_uncurry_right
      (fun Y => SFLean.Full.W.PATH012.euclideanBridge_finite N s X Y)
      (fun Y => SFLean.Full.W.PATH012.euclideanBridge_finite N t Y Z))
    (fun Y => by
      let := SFLean.Full.W.PATH012.euclideanBridge_finite N s X Y
      let := SFLean.Full.W.PATH012.euclideanBridge_finite N t Y Z
      infer_instance)
  calc
    _ = ∫⁻ p, G p ∂(euclideanBridge N (addDuration s t) X Z).map
        (splitEuclidean N s t) := by
      rw [lintegral_map hG (SFLean.Full.W.PATH012.continuous_splitEuclidean N s t).measurable]
      exact lintegral_congr fun x => congrArg (fun z => F (x (prefixTime s t oneTime)) * z)
        (bridgeWeight_split N L r s t W hm hW x)
    _ = ∫⁻ p, G p ∂(configurationLebesgue N).bind K := by
      rw [SFLean.Full.W.PATH018.euclidean_split]
      rfl
    _ = ∫⁻ Y, ∫⁻ p, G p ∂K Y ∂configurationLebesgue N :=
      Measure.lintegral_bind hK.aemeasurable hG.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro Y
      let := SFLean.Full.W.PATH012.euclideanBridge_finite N s X Y
      let := SFLean.Full.W.PATH012.euclideanBridge_finite N t Y Z
      rw [lintegral_map hG measurable_prodMk_left]
      change (∫⁻ p, F Y * (bridgeWeight N L r s W p.1 * bridgeWeight N L r t W p.2)
        ∂(euclideanBridge N s X Y).prod (euclideanBridge N t Y Z)) = _
      rw [lintegral_const_mul (F Y) (show Measurable (fun p : Path N × Path N =>
        bridgeWeight N L r s W p.1 * bridgeWeight N L r t W p.2) from
          (hs.comp measurable_fst).mul (ht.comp measurable_snd)), lintegral_prod_mul hs.aemeasurable ht.aemeasurable,
        ← mul_assoc]
      rfl

end SFLean.Full.W.RESID218
