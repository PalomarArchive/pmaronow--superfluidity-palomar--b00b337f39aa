module

public import SFLean.W.CYW013.Sectors
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.CYW013
open SFLean.Full.Defs.Paths SFLean.Full.Cycles

theorem measurable_map_family {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure B) [SFinite μ] (F : A × B → C) (hF : Measurable F) :
    Measurable (fun a => μ.map (fun b => F (a, b))) := by
  have h := (Measure.measurable_map F hF).comp
    (Measurable.map_prodMk_left (ν := μ) (α := A))
  simpa only [Function.comp_def, Measure.map_map hF measurable_prodMk_left] using h

theorem measurable_euclidean_paths_joint (N : ℕ) (t : Duration) :
    Measurable (fun p : (Start N × Start N) × (Direction N → Noise) =>
      euclideanPaths N t p.1.1 p.1.2 p.2) := by
  let F (p : (Start N × Start N) × (Direction N → C(Time, ℝ))) : ContainerPath N :=
    ⟨fun u i => WithLp.toLp 2 (fun c =>
      p.1.1 i c + u.val * (p.1.2 i c - p.1.1 i c) +
        Real.sqrt (2 * t.val) * p.2 (i, c) u), by fun_prop⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p :
      ((Start N × Start N) × (Direction N → C(Time, ℝ))) × Time =>
        fun i => WithLp.toLp 2 (fun c =>
          p.1.1.1 i c + p.2.val * (p.1.1.2 i c - p.1.1.1 i c) +
            Real.sqrt (2 * t.val) * p.1.2 (i, c) p.2))
    fun_prop
  have hb : Measurable (fun p : (Start N × Start N) × (Direction N → Noise) =>
      fun d => bridge (p.2 d)) :=
    Measurable.of_eval fun d =>
      measurable_bridge.comp ((measurable_pi_apply d).comp measurable_snd)
  have h := hF.measurable.comp (measurable_fst.prodMk hb)
  simpa only [Function.comp_def, F, euclideanPaths] using h

theorem euclidean_kernel_measurable : EuclideanKernelMeasurableStatement := by
  intro N t
  have : IsProbabilityMeasure noiseLaw := by
    unfold noiseLaw
    infer_instance
  have : IsProbabilityMeasure (independentNoise N) := by
    unfold independentNoise
    infer_instance
  have hn : Measurable (fun p : Start N × Start N =>
      normalizedEuclideanBridge N t p.1 p.2) :=
    measurable_map_family (independentNoise N) _ (measurable_euclidean_paths_joint N t)
  have hw : Measurable (fun p : Start N × Start N => endpointWeight N t p.1 p.2) := by
    unfold endpointWeight heatDensity
    fun_prop
  apply Measure.measurable_of_measurable_coe
  intro s hs
  change Measurable (fun p : Start N × Start N =>
    endpointWeight N t p.1 p.2 * normalizedEuclideanBridge N t p.1 p.2 s)
  exact hw.mul ((Measure.measurable_coe hs).comp hn)

theorem loop_winding_measurable (L : Length) : Measurable (loopWinding L) :=
  (measurable_const : Measurable (fun _ : Loop L => L.val⁻¹)).smul (displacement_measurable L)

theorem winding_projected_endpoints (L : Length) (k : Z3) (X : Start 1)
    (x : ContainerPath 1) (hx : x zeroTime = X ∧
      x oneTime = liftedEndpoint 1 L X (fun _ => k)) :
    loopWinding L (particlePath 1 L (projectedPath 1 L x) 0) = integerVector k := by
  have hz : isLift L (particlePath 1 L (projectedPath 1 L x) 0)
      (containerParticlePath 1 x 0) := fun _ _ => rfl
  rw [loopWinding, displacement_eq_of_lift L _ _ hz]
  change L.val⁻¹ • (x oneTime 0 - x zeroTime 0) = _
  rw [hx.1, hx.2]
  simp [liftedEndpoint, smul_smul, ne_of_gt L.property]

theorem sector_fiber_winding (he : EuclideanEndpointStatement)
    (L : Length) (t : Duration) (k : Z3) (X : Start 1) :
    ∀ᵐ γ ∂(euclideanBridge 1 t X (liftedEndpoint 1 L X (fun _ => k))).map
      (fun x => particlePath 1 L (projectedPath 1 L x) 0),
      loopWinding L γ = integerVector k := by
  rw [ae_map_iff (measurable_projected_particle L).aemeasurable
    (measurableSet_eq_fun (loop_winding_measurable L) measurable_const)]
  have h : ∀ᵐ x ∂euclideanBridge 1 t X (liftedEndpoint 1 L X (fun _ => k)),
      x zeroTime = X ∧ x oneTime = liftedEndpoint 1 L X (fun _ => k) :=
    Measure.ae_smul_measure (he 1 t X (liftedEndpoint 1 L X (fun _ => k))).2 _
  exact h.mono (fun x hx => winding_projected_endpoints L k X x hx)

theorem LoopSectorSupportStatement_holds : SFLean.Full.Cycles.LoopSectorSupportStatement := by
  intro he _ _ L t k
  have hs : MeasurableSet {γ : Loop L | ¬loopWinding L γ = integerVector k} :=
    (measurableSet_eq_fun (loop_winding_measurable L) measurable_const).compl
  rw [ae_iff]
  unfold loopSector
  rw [Measure.bind_apply hs (sector_fiber_measurable euclidean_kernel_measurable L t k).aemeasurable]
  apply lintegral_eq_zero_of_ae_eq_zero
  exact ae_of_all _ (fun X => ae_iff.mp (sector_fiber_winding he L t k X))

end SFLean.Full.W.CYW013
