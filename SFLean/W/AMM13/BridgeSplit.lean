module

public import SFLean.W.AMM13.BridgeEvents
public import SFLean.W.SLW040.BridgeTools
public import SFLean.W.SLW015.Motion
public import OAI.Analysis.HardSphere.Bridges.BridgeWiener

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.AMM13
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab SFLean.Full.Contrib.AMM13

def particleEvent (B : Set SinglePath) : Set (Path 1) := {w | particle w 0 ∈ B}

theorem particleEvent_measurable {B : Set SinglePath} (hB : MeasurableSet B) :
    MeasurableSet (particleEvent B) := hB.preimage particle_continuous.measurable

theorem euclidean_prefix_split (β : Duration) (X Z : Start 1)
    (B : Set SinglePath) (hB : MeasurableSet B) :
    euclideanBridge 1 (addDuration β β) X Z (prefixEvent B) =
      ∫⁻ M, euclideanBridge 1 β X M (particleEvent B)*endpointWeight 1 β M Z
        ∂configurationLebesgue 1 := by
  letI : ∀ M, IsFiniteMeasure (euclideanBridge 1 β X M) := fun M => PATH012.euclideanBridge_finite 1 β X M
  letI : ∀ M, IsFiniteMeasure (euclideanBridge 1 β M Z) := fun M => PATH012.euclideanBridge_finite 1 β M Z
  have hS := particleEvent_measurable hB
  have hC := hS.prod (MeasurableSet.univ : MeasurableSet (univ : Set (Path 1)))
  have he : (SLW040.splitPair β β) ⁻¹' (particleEvent B ×ˢ univ) = prefixEvent B := by
    ext w
    simp only [mem_preimage, mem_prod, mem_univ, and_true]
    change particle (SLW040.splitPair β β w).1 0 ∈ B ↔ left (particle w 0) ∈ B
    have heq : particle (SLW040.splitPair β β w).1 0 = left (particle w 0) := by
      apply ContinuousMap.ext
      intro a
      change w (prefixTime β β a) 0 = w (leftTime a) 0
      apply congrArg (fun u : Time => w u 0)
      apply Subtype.ext
      change β.val/(β.val+β.val)*a.val = a.val/2
      field_simp [β.property.ne']
      <;> ring
    rw [heq]
  calc
    _ = ((euclideanBridge 1 (addDuration β β) X Z).map
        (SLW040.splitPair β β)) (particleEvent B ×ˢ univ) := by
      rw [Measure.map_apply (SLW040.continuous_splitPair β β).measurable hC, he]
    _ = ((configurationLebesgue 1).bind
        (fun M => (euclideanBridge 1 β X M).prod (euclideanBridge 1 β M Z)))
        (particleEvent B ×ˢ univ) := by rw [SLW040.euclidean_splitPair]
    _ = ∫⁻ M, ((euclideanBridge 1 β X M).prod (euclideanBridge 1 β M Z))
        (particleEvent B ×ˢ univ) ∂configurationLebesgue 1 :=
      Measure.bind_apply hC (SLW040.measurable_euclidean_product 1 β β X Z).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro M
      rw [Measure.prod_prod, SLW015.euclidean_mass]

theorem duration_double (t : ℝ) (ht : 0 < t) :
    duration (2*t) = addDuration (duration t) (duration t) := by
  apply Subtype.ext
  simp only [duration, ht, ite_true, addDuration, show 0 < 2*t by positivity]
  ring

theorem unpinned_particle (t : ℝ) (ht : 0 < t) (y : R3)
    (B : Set SinglePath) (hB : MeasurableSet B) :
    (∫⁻ M, euclideanBridge 1 (duration t) (fun _ => y) M (particleEvent B)
      ∂configurationLebesgue 1) = motion t y B := by
  have hS := particleEvent_measurable hB
  have hm : Measurable (fun M : Start 1 => euclideanBridge 1 (duration t) (fun _ => y) M) :=
    (SLW015.measurable_euclidean_bridge 1 (duration t)).of_uncurry_left
  have hp : MeasurePreserving OAI.HardSphere.Bridge.rawNoise
      (OAI.HardSphere.coordinateWiener 1) AFC.coordinateLaw :=
    OAI.HardSphere.Bridge.rawNoise_preserving
  have hmotion : Measurable (SLW015.euclideanMotion 1 (duration t) (fun _ => y)) :=
    (SLW015.continuous_euclideanMotion 1 (duration t)).measurable.comp
      (measurable_const.prodMk measurable_id)
  rw [← Measure.bind_apply hS hm.aemeasurable, SLW015.motion_from_bridges,
    Measure.map_apply hmotion hS, AFC.motion_coordinate, ← hp.map_eq,
    Measure.map_map (AFC.assemble_continuous t y).measurable hp.measurable,
    Measure.map_apply ((AFC.assemble_continuous t y).measurable.comp hp.measurable) hB]
  congr 1
  ext w
  change particle (SLW015.euclideanMotion 1 (duration t) (fun _ => y) w) 0 ∈ B ↔
    AFC.assemble t y (OAI.HardSphere.Bridge.rawNoise w) ∈ B
  have he : particle (SLW015.euclideanMotion 1 (duration t) (fun _ => y) w) 0 =
      AFC.assemble t y (OAI.HardSphere.Bridge.rawNoise w) := by
    ext a c
    change y c+Real.sqrt (2*(duration t).val)*w (0,c) a = y c+Real.sqrt (2*t)*w (0,c) a
    rw [show (duration t).val = t by simp [duration, ht]]
  rw [he]

end SFLean.Full.W.AMM13
