module

public import SFLean.W.AFC.LawMaps
public import OAI.Analysis.HardSphere.Bridges.NormalizedPrefix
public import OAI.Analysis.HardSphere.Bridges.WienerStart

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.W.AFC02
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab SFLean.Full.Contrib.AFC
open SFLean.Full.W.AFC

def midTime : Time := ⟨1/2, by norm_num, by norm_num⟩

def splitCoordinates (f : Fin 3 → C(Time, ℝ)) :
    (Fin 3 → C(Time, ℝ)) × (Fin 3 → C(Time, ℝ)) :=
  (fun j => OAI.HardSphere.Wiener.normalizedPrefix midTime (f j),
    fun j => OAI.HardSphere.Wiener.normalizedSuffix midTime (f j))

theorem splitCoordinates_preserving :
    MeasurePreserving splitCoordinates coordinateLaw (coordinateLaw.prod coordinateLaw) := by
  let : IsProbabilityMeasure wiener := by
    change IsProbabilityMeasure OAI.HardSphere.Wiener.wiener
    infer_instance
  have hs := OAI.HardSphere.Wiener.normalized_split_preserving midTime
    (by norm_num [midTime]) (by norm_num [midTime])
  have h : MeasurePreserving
      (fun f : Fin 3 → C(Time, ℝ) => fun j =>
        (OAI.HardSphere.Wiener.normalizedPrefix midTime (f j),
          OAI.HardSphere.Wiener.normalizedSuffix midTime (f j)))
      coordinateLaw (Measure.pi fun _ : Fin 3 => wiener.prod wiener) := by
    refine ⟨by unfold OAI.HardSphere.Wiener.normalizedPrefix
                  OAI.HardSphere.Wiener.normalizedSuffix; fun_prop, ?_⟩
    change (Measure.pi fun _ : Fin 3 => OAI.HardSphere.Wiener.wiener).map _ =
      Measure.pi fun _ : Fin 3 =>
        OAI.HardSphere.Wiener.wiener.prod OAI.HardSphere.Wiener.wiener
    rw [Measure.pi_map_pi (fun _ : Fin 3 => hs.measurable.aemeasurable)]
    simp_rw [hs.map_eq]
  exact (measurePreserving_arrowProdEquivProdArrow C(Time, ℝ) C(Time, ℝ) (Fin 3)
    (fun _ => wiener) (fun _ => wiener)).comp h

theorem intervalTime_first_half (a : Time) :
    intervalTime 0 (1/2) a = OAI.HardSphere.Wiener.prefixTime midTime a := by
  unfold intervalTime
  rw [show (1-a.val)*0+a.val*(1/2) =
    (OAI.HardSphere.Wiener.prefixTime midTime a).val by
      dsimp [OAI.HardSphere.Wiener.prefixTime, midTime]
      ring]
  exact clampTime_coe _

theorem intervalTime_second_half (a : Time) :
    intervalTime (1/2) 1 a = OAI.HardSphere.Wiener.suffixTime midTime a := by
  unfold intervalTime
  rw [show (1-a.val)*(1/2)+a.val*1 =
    (OAI.HardSphere.Wiener.suffixTime midTime a).val by
      dsimp [OAI.HardSphere.Wiener.suffixTime, midTime]
      ring]
  exact clampTime_coe _

theorem sqrt_half_scale (t : ℝ) (ht : 0 < t) :
    Real.sqrt (2*t) * (Real.sqrt (1/2))⁻¹ = Real.sqrt (2*(2*t)) := by
  have h : Real.sqrt (2*(2*t)) * Real.sqrt (1/2) = Real.sqrt (2*t) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  rw [← h, mul_assoc, mul_inv_cancel₀ (by positivity : Real.sqrt (1/2) ≠ 0), mul_one]

theorem coordinateLaw_start_zero :
    ∀ᵐ f ∂coordinateLaw, ∀ j : Fin 3, f j zeroTime = 0 := by
  rw [ae_all_iff]
  intro j
  have h := measurePreserving_eval (fun _ : Fin 3 => OAI.HardSphere.Wiener.wiener) j
  exact h.quasiMeasurePreserving.ae OAI.HardSphere.wiener_start_zero

theorem halfPair_assemble (t : ℝ) (ht : 0 < t) (f : Fin 3 → C(Time, ℝ))
    (hf : ∀ j, f j zeroTime = 0) :
    halfPair (assemble (2*t) 0 f) =
      (assemble t 0 (splitCoordinates f).1, assemble t 0 (splitCoordinates f).2) := by
  apply Prod.ext
  · ext a j
    simp only [halfPair, increment, assemble, splitCoordinates, ContinuousMap.coe_mk,
      zero_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, OAI.HardSphere.Wiener.normalizedPrefix,
      smul_apply, ContinuousMap.smul_apply, OAI.HardSphere.Wiener.prefixMap_apply]
    rw [intervalTime_first_half,
      show clampTime 0 = zeroTime from clampTime_coe zeroTime, hf, mul_zero, sub_zero]
    change _ = Real.sqrt (2*t) * ((Real.sqrt (1/2))⁻¹ * _)
    rw [← mul_assoc (Real.sqrt (2*t)), sqrt_half_scale t ht]
  · ext a j
    simp only [halfPair, increment, assemble, splitCoordinates, ContinuousMap.coe_mk,
      zero_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, OAI.HardSphere.Wiener.normalizedSuffix,
      smul_apply, ContinuousMap.smul_apply, OAI.HardSphere.Wiener.suffixMap_apply]
    rw [intervalTime_second_half,
      show clampTime (1/2) = midTime from clampTime_coe midTime]
    change _ = Real.sqrt (2*t) * ((Real.sqrt (1-(1/2)))⁻¹ * _)
    rw [show (1-(1/2) : ℝ) = 1/2 by norm_num,
      ← mul_assoc (Real.sqrt (2*t)), sqrt_half_scale t ht, mul_sub]

theorem HalfMotionLawStatement_holds : SFLean.Full.Contrib.AFC.HalfMotionLawStatement := by
  intro t ht
  let : IsProbabilityMeasure wiener := by
    change IsProbabilityMeasure OAI.HardSphere.Wiener.wiener
    infer_instance
  let : IsProbabilityMeasure coordinateLaw := by unfold coordinateLaw; infer_instance
  have hm : Measurable halfPair :=
    (increment_continuous 0 (1/2)).measurable.prodMk
      (increment_continuous (1/2) 1).measurable
  rw [motion_coordinate (2*t) 0, motion_coordinate t 0,
    Measure.map_map hm (assemble_continuous (2*t) 0).measurable,
    Measure.map_prod_map _ _ (assemble_continuous t 0).measurable
      (assemble_continuous t 0).measurable,
    ← splitCoordinates_preserving.map_eq,
    Measure.map_map ((assemble_continuous t 0).measurable.prodMap
      (assemble_continuous t 0).measurable) splitCoordinates_preserving.measurable]
  apply Measure.map_congr
  filter_upwards [coordinateLaw_start_zero] with f hf
  exact halfPair_assemble t ht f hf

end SFLean.Full.W.AFC02
