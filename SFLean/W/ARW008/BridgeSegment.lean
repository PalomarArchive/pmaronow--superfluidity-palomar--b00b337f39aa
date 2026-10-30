module

public import SFLean.W.ARW008.CoordinateBridge

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ARW008

open SFLean.Full.Defs.Paths SFLean.Full.Area

def endpointPositions (t : Duration) (X Y : R3) (u v : Time)
    (e : Direction 1 → Bool → ℝ) : R3 × R3 :=
  (WithLp.toLp 2 (fun c => X c+u.val*(Y c-X c)+Real.sqrt (2*t.val)*e (0,c) false),
   WithLp.toLp 2 (fun c => X c+v.val*(Y c-X c)+Real.sqrt (2*t.val)*e (0,c) true))

theorem endpointPositions_continuous (t : Duration) (X Y : R3) (u v : Time) :
    Continuous (endpointPositions t X Y u v) := by
  unfold endpointPositions
  fun_prop

theorem segment_continuous (u v : Time) : Continuous (segment u v) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Path × Time => p.1 (segmentTime u v p.2))
  have ht : Continuous (segmentTime u v) := by unfold segmentTime; fun_prop
  fun_prop

theorem segment_scale (t : Duration) (u v : Time) (h : u.val < v.val) :
    Real.sqrt (2*(segmentDuration t u v h).val) * (Real.sqrt (v.val-u.val))⁻¹ =
      Real.sqrt (2*t.val) := by
  have hs : Real.sqrt (v.val-u.val) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr h))
  change Real.sqrt (2*(t.val*(v.val-u.val))) * (Real.sqrt (v.val-u.val))⁻¹ = _
  rw [show 2*(t.val*(v.val-u.val)) = (2*t.val)*(v.val-u.val) by ring,
    Real.sqrt_mul (mul_nonneg (by norm_num) t.property.le),
    mul_assoc, mul_inv_cancel₀ hs, mul_one]

theorem segment_physicalBridge (t : Duration) (X Y : R3) (u v : Time)
    (h : u.val < v.val) (b : CoordinateNoise) :
    segment u v (physicalBridge t X Y b) =
      physicalBridge (segmentDuration t u v h)
        (endpointPositions t X Y u v (coordinateEndpoints u v b)).1
        (endpointPositions t X Y u v (coordinateEndpoints u v b)).2
        (coordinateResidual u v b) := by
  ext s c
  change X c+(segmentTime u v s).val*(Y c-X c)+
      Real.sqrt (2*t.val)*b (0,c) (segmentTime u v s) = _
  simp only [physicalBridge, endpointPositions, coordinateEndpoints, scalarEndpoints,
    coordinateResidual, scalarResidual, ContinuousMap.coe_mk, PiLp.toLp_apply,
    Bool.false_eq_true, ↓reduceIte, smul_apply,
    ContinuousMap.smul_apply, smul_eq_mul, scalarRemainder_apply]
  rw [← mul_assoc (Real.sqrt (2*(segmentDuration t u v h).val))
    (Real.sqrt (v.val-u.val))⁻¹, segment_scale t u v h]
  dsimp [segmentTime]
  ring

theorem bridge_segment_disintegration (t : Duration) (X Y : R3) (u v : Time)
    (h : u.val < v.val) :
    (singleBridge t X Y).map (segment u v) =
      ((singleBridge t X Y).map (fun x => (x u, x v))).bind
        (fun z => singleBridge (segmentDuration t u v h) z.1 z.2) := by
  let : IsProbabilityMeasure coordinateLaw := by unfold coordinateLaw; infer_instance
  let τ := segmentDuration t u v h
  let E := endpointPositions t X Y u v
  let ν := coordinateLaw.map (coordinateEndpoints u v)
  let G (p : (Direction 1 → Bool → ℝ) × CoordinateNoise) : Path :=
    physicalBridge τ (E p.1).1 (E p.1).2 p.2
  have hE : Continuous E := endpointPositions_continuous t X Y u v
  have hG : Continuous G := (physicalBridge_continuous τ).comp
    ((hE.comp continuous_fst).prodMk continuous_snd)
  have hJ : Measurable (fun b => (coordinateEndpoints u v b, coordinateResidual u v b)) :=
    (coordinateEndpoints_continuous u v).measurable.prodMk
      (coordinateResidual_continuous u v).measurable
  have hμ : (singleBridge t X Y).map (segment u v) = (ν.prod coordinateLaw).map G := by
    rw [singleBridge_eq, Measure.map_map (segment_continuous u v).measurable
      (physicalBridge_fixed_continuous t X Y).measurable]
    calc
      _ = (coordinateLaw.map
          (fun b => (coordinateEndpoints u v b, coordinateResidual u v b))).map G := by
        rw [Measure.map_map hG.measurable hJ]
        congr 1
        funext b
        exact segment_physicalBridge t X Y u v h b
      _ = _ := by rw [coordinate_joint_law u v h]
  have hη : (singleBridge t X Y).map (fun x => (x u, x v)) = ν.map E := by
    rw [singleBridge_eq, Measure.map_map
      ((ContinuousMap.measurable_eval u).prodMk (ContinuousMap.measurable_eval v))
      (physicalBridge_fixed_continuous t X Y).measurable,
      Measure.map_map hE.measurable (coordinateEndpoints_continuous u v).measurable]
    rfl
  rw [hμ, hη]
  ext s hs
  rw [Measure.map_apply hG.measurable hs,
    Measure.bind_apply hs (singleBridge_kernel_measurable τ).aemeasurable,
    lintegral_map (f := fun z : R3 × R3 => singleBridge τ z.1 z.2 s)
      ((Measure.measurable_coe hs).comp (singleBridge_kernel_measurable τ)) hE.measurable]
  simp_rw [singleBridge_eq, Measure.map_apply
    (physicalBridge_fixed_continuous τ _ _).measurable hs]
  rw [Measure.prod_apply (hG.measurable hs)]
  rfl

theorem BridgeSegmentDisintegrationStatement_holds :
    SFLean.Full.Area.BridgeSegmentDisintegrationStatement := by
  intro _ t X Y u v h
  exact bridge_segment_disintegration t X Y u v h

end SFLean.Full.W.ARW008
