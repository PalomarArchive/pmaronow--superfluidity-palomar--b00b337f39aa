module

public import SFLean.W.ARW008.ScalarSegment
public import SFLean.Full.Defs.Paths.OAIBridge

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ARW008

open SFLean.Full.Defs.Paths SFLean.Full.Area

abbrev CoordinateNoise := Direction 1 → ScalarPath

def coordinateLaw : Measure CoordinateNoise :=
  Measure.pi (fun _ => OAI.HardSphere.Wiener.bridgeLaw)

def coordinateEndpoints (u v : Time) (b : CoordinateNoise) : Direction 1 → Bool → ℝ :=
  fun d => scalarEndpoints u v (b d)

def coordinateResidual (u v : Time) (b : CoordinateNoise) : CoordinateNoise :=
  fun d => scalarResidual u v (b d)

theorem coordinateEndpoints_continuous (u v : Time) : Continuous (coordinateEndpoints u v) := by
  exact continuous_pi fun d => (scalarEndpoints_continuous u v).comp (continuous_apply d)

theorem coordinateResidual_continuous (u v : Time) : Continuous (coordinateResidual u v) := by
  exact continuous_pi fun d => (scalarResidual u v).continuous.comp (continuous_apply d)

theorem coordinate_joint_law (u v : Time) (h : u.val < v.val) :
    coordinateLaw.map (fun b => (coordinateEndpoints u v b, coordinateResidual u v b)) =
      (coordinateLaw.map (coordinateEndpoints u v)).prod coordinateLaw := by
  let μ := OAI.HardSphere.Wiener.bridgeLaw.map (scalarEndpoints u v)
  have he : coordinateLaw.map (coordinateEndpoints u v) = Measure.pi (fun _ : Direction 1 => μ) := by
    unfold coordinateLaw coordinateEndpoints
    rw [Measure.pi_map_pi (fun _ => (scalarEndpoints_continuous u v).measurable.aemeasurable)]
  have hj : coordinateLaw.map
      (fun b d => (scalarEndpoints u v (b d), scalarResidual u v (b d))) =
      Measure.pi (fun _ : Direction 1 => μ.prod OAI.HardSphere.Wiener.bridgeLaw) := by
    unfold coordinateLaw
    rw [Measure.pi_map_pi (fun _ => ((scalarEndpoints_continuous u v).measurable.prodMk
      (scalarResidual u v).continuous.measurable).aemeasurable)]
    simp only [scalar_joint_law u v h]
    rfl
  have hp := measurePreserving_arrowProdEquivProdArrow (Bool → ℝ) ScalarPath (Direction 1)
    (fun _ => μ) (fun _ => OAI.HardSphere.Wiener.bridgeLaw)
  rw [he]
  calc
    _ = (coordinateLaw.map
        (fun b d => (scalarEndpoints u v (b d), scalarResidual u v (b d)))).map
          (MeasurableEquiv.arrowProdEquivProdArrow (Bool → ℝ) ScalarPath (Direction 1)) := by
      rw [Measure.map_map hp.measurable (by
        exact Measurable.of_eval fun d =>
          ((scalarEndpoints_continuous u v).measurable.comp (measurable_pi_apply d)).prodMk
            ((scalarResidual u v).continuous.measurable.comp (measurable_pi_apply d)))]
      rfl
    _ = _ := by
      rw [hj]
      exact hp.map_eq

def physicalBridge (t : Duration) (X Y : R3) (b : CoordinateNoise) : Path :=
  ⟨fun s => WithLp.toLp 2 (fun c =>
    X c+s.val*(Y c-X c)+Real.sqrt (2*t.val)*b (0,c) s), by fun_prop⟩

theorem physicalBridge_continuous (t : Duration) :
    Continuous (fun p : (R3 × R3) × CoordinateNoise => physicalBridge t p.1.1 p.1.2 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ((R3 × R3) × CoordinateNoise) × Time =>
    WithLp.toLp 2 (fun c => p.1.1.1 c+p.2.val*(p.1.1.2 c-p.1.1.1 c)+
      Real.sqrt (2*t.val)*p.1.2 (0,c) p.2))
  fun_prop

theorem physicalBridge_fixed_continuous (t : Duration) (X Y : R3) :
    Continuous (physicalBridge t X Y) :=
  (physicalBridge_continuous t).comp
    (show Continuous (fun b : CoordinateNoise => ((X,Y), b)) from
      continuous_const.prodMk continuous_id)

theorem singleBridge_eq (t : Duration) (X Y : R3) :
    singleBridge t X Y = coordinateLaw.map (physicalBridge t X Y) := by
  have hm : Measurable (fun z : ContainerPath 1 => containerParticlePath 1 z 0) := by
    apply Continuous.measurable
    unfold containerParticlePath
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ContainerPath 1 × Time => p.1 p.2 0)
    fun_prop
  have hc : (independentNoise 1).map
      (fun ω d => OAI.HardSphere.Wiener.bridge (ω d)) = coordinateLaw := by
    change (Measure.pi (fun _ : Direction 1 => OAI.HardSphere.Wiener.law)).map
      (fun ω d => OAI.HardSphere.Wiener.bridge (ω d)) =
      Measure.pi (fun _ : Direction 1 => OAI.HardSphere.Wiener.bridgeLaw)
    rw [Measure.pi_map_pi (fun _ => OAI.HardSphere.Wiener.measurable_bridge.aemeasurable)]
    rfl
  have hb : (fun ω => containerParticlePath 1 (euclideanPaths 1 t (fun _ => X) (fun _ => Y) ω) 0) =
      physicalBridge t X Y ∘ (fun ω d => OAI.HardSphere.Wiener.bridge (ω d)) := by
    funext ω
    ext s c
    change X c+s.val*(Y c-X c)+Real.sqrt (2*t.val)*bridge (ω (0,c)) s = _
    rw [OAIBridge.bridge_correspondence.1]
    rfl
  rw [singleBridge, normalizedEuclideanBridge,
    Measure.map_map hm (measurable_euclideanPaths 1 t (fun _ => X) (fun _ => Y))]
  change (independentNoise 1).map
    (fun ω => containerParticlePath 1 (euclideanPaths 1 t (fun _ => X) (fun _ => Y) ω) 0) = _
  rw [hb, ← Measure.map_map
    (f := fun ω : Direction 1 → Noise => fun d => OAI.HardSphere.Wiener.bridge (ω d))
    (physicalBridge_fixed_continuous t X Y).measurable
    (Measurable.of_eval fun d => OAI.HardSphere.Wiener.measurable_bridge.comp (measurable_pi_apply d)), hc]

theorem singleBridge_kernel_measurable (t : Duration) :
    Measurable (fun z : R3 × R3 => singleBridge t z.1 z.2) := by
  let : IsProbabilityMeasure coordinateLaw := by unfold coordinateLaw; infer_instance
  have hF := (physicalBridge_continuous t).measurable
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp_rw [singleBridge_eq, Measure.map_apply
    (physicalBridge_fixed_continuous t _ _).measurable hs]
  exact measurable_measure_prodMk_left (hF hs)

end SFLean.Full.W.ARW008
