module

public import SFLean.W.CRM07.Gaussian

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.CRM07
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.CRM

theorem euclideanBridge_finite (j : ℕ) (t : SFLean.Full.Defs.Paths.Duration)
    (X Y : SFLean.Full.Defs.Paths.Start j) :
    IsFiniteMeasure (SFLean.Full.Defs.Paths.euclideanBridge j t X Y) := by
  let : IsProbabilityMeasure SFLean.Full.Defs.Paths.noiseLaw := by
    unfold SFLean.Full.Defs.Paths.noiseLaw
    infer_instance
  let : IsProbabilityMeasure (SFLean.Full.Defs.Paths.independentNoise j) := by
    unfold SFLean.Full.Defs.Paths.independentNoise
    infer_instance
  let : IsProbabilityMeasure (SFLean.Full.Defs.Paths.normalizedEuclideanBridge j t X Y) := by
    unfold SFLean.Full.Defs.Paths.normalizedEuclideanBridge
    infer_instance
  apply Measure.smul_finite
  exact ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)

theorem bridgeEvent_integral (j : ℕ) (t : SFLean.Full.Defs.Paths.Duration)
    (X Y : SFLean.Full.Defs.Paths.Start j)
    (S : Set (SFLean.Full.Defs.Paths.ContainerPath j)) (hS : MeasurableSet S) :
    Integrable (fun noise => S.indicator (fun _ => (1 : ℝ))
      (SFLean.Full.Defs.Paths.euclideanPaths j t X Y noise))
        (SFLean.Full.Defs.Paths.independentNoise j) ∧
    (SFLean.Full.Defs.Paths.euclideanBridge j t X Y S).toReal =
      (SFLean.Full.Defs.Paths.endpointWeight j t X Y).toReal *
        ∫ noise, S.indicator (fun _ => (1 : ℝ))
          (SFLean.Full.Defs.Paths.euclideanPaths j t X Y noise)
            ∂SFLean.Full.Defs.Paths.independentNoise j := by
  let : IsProbabilityMeasure SFLean.Full.Defs.Paths.noiseLaw := by
    unfold SFLean.Full.Defs.Paths.noiseLaw
    infer_instance
  let : IsProbabilityMeasure (SFLean.Full.Defs.Paths.independentNoise j) := by
    unfold SFLean.Full.Defs.Paths.independentNoise
    infer_instance
  have hm := SFLean.Full.Defs.Paths.measurable_euclideanPaths j t X Y
  have hs := hS.preimage hm
  constructor
  · exact (integrable_const (1 : ℝ)).indicator hs
  · rw [SFLean.Full.Defs.Paths.euclideanBridge, Measure.smul_apply, smul_eq_mul,
      ENNReal.toReal_mul, SFLean.Full.Defs.Paths.normalizedEuclideanBridge,
      Measure.map_apply hm hS]
    congr 1
    exact (integral_indicator_one hs).symm

theorem bridgeWeight_zero (U : Set Point) (r : ℝ) (j : ℕ)
    (t : SFLean.Full.Defs.Paths.Duration) (X Y : Config j)
    (noise : Direction j → SFLean.Full.Defs.Paths.Noise) :
    SFLean.Full.Contrib.BHYP.pathWeight (flatDomain U r j) (fun _ => 0) t
      (SFLean.Full.Contrib.BHYP.bridgePoint (Direction j) (fun _ => 1) t
        (flatten j X) (flatten j Y) noise) =
      (SFLean.Full.Thermal.Slab.survival (pathGeometry (.container U)) j r).indicator
        (fun _ => (1 : ℝ)) (SFLean.Full.Defs.Paths.euclideanPaths j t
          (SFLean.Full.Contrib.ARM.toStart X) (SFLean.Full.Contrib.ARM.toStart Y) noise) := by
  classical
  rw [SFLean.Full.Contrib.BHYP.pathWeight, bridge_survival]
  simp only [integral_zero, mul_zero, Real.exp_zero]
  rfl

theorem labelledKernel_eq_integral (U : Set Point) (hU : IsOpen U) (r : ℝ) (j : ℕ)
    (t : SFLean.Full.Defs.Paths.Duration) (X Y : Config j) :
    Integrable (fun noise => SFLean.Full.Contrib.BHYP.pathWeight (flatDomain U r j)
      (fun _ => 0) t (SFLean.Full.Contrib.BHYP.bridgePoint (Direction j) (fun _ => 1) t
        (flatten j X) (flatten j Y) noise))
      (SFLean.Full.Contrib.BHYP.bridgeNoiseLaw (Direction j)) ∧
    (zeroKernel (.container U)).labelled r j (fun _ => 0) t.val X Y =
      SFLean.Full.Contrib.BHYP.gaussianDensity (Direction j) (fun _ => 1) t
        (flatten j X) (flatten j Y) *
      ∫ noise, SFLean.Full.Contrib.BHYP.pathWeight (flatDomain U r j) (fun _ => 0) t
        (SFLean.Full.Contrib.BHYP.bridgePoint (Direction j) (fun _ => 1) t
          (flatten j X) (flatten j Y) noise)
          ∂SFLean.Full.Contrib.BHYP.bridgeNoiseLaw (Direction j) := by
  have ht : SFLean.Full.Thermal.Slab.duration t.val = t := by
    apply Subtype.ext
    simp [SFLean.Full.Thermal.Slab.duration, t.property]
  obtain ⟨hi, he⟩ := bridgeEvent_integral j t
    (SFLean.Full.Contrib.ARM.toStart X) (SFLean.Full.Contrib.ARM.toStart Y)
    (SFLean.Full.Thermal.Slab.survival (pathGeometry (.container U)) j r)
    (container_survival_measurable U hU r j)
  simp_rw [bridgeWeight_zero]
  refine ⟨hi, ?_⟩
  change (SFLean.Full.Thermal.Slab.labelledKernel (pathGeometry (.container U)) j r
    t.val (SFLean.Full.Contrib.ARM.toStart X) (SFLean.Full.Contrib.ARM.toStart Y)).toReal = _
  simpa only [SFLean.Full.Thermal.Slab.labelledKernel, SFLean.Full.Thermal.Slab.freeBridge,
    pathGeometry, ht, endpointWeight_toReal, SFLean.Full.Contrib.BHYP.bridgeNoiseLaw,
    SFLean.Full.Defs.Paths.independentNoise] using he

theorem BridgeKernelTransportStatement_holds :
    SFLean.Full.Contrib.CRM.BridgeKernelTransportStatement := by
  intro _ U hU r j _ t X Y
  exact congrArg (fun a : ℝ => (a : ℂ))
    (labelledKernel_eq_integral U hU.1.1 r j t X Y).2

end SFLean.Full.W.CRM07
