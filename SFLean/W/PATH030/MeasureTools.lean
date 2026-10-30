module

public import SFLean.W.PATH030.Geometry

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.PATH030
open SFLean.Full.Defs.Paths SFLean.Full.Winding

theorem measurable_measure_sum {ι A B : Type*} [Countable ι]
    [MeasurableSpace A] [MeasurableSpace B] (f : ι → A → Measure B)
    (hf : ∀ i, Measurable (f i)) : Measurable (fun x => Measure.sum (fun i => f i x)) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [Measure.sum_apply _ hs]
  exact Measurable.tsum (fun i => (Measure.measurable_coe hs).comp (hf i))

theorem map_bind_eq {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) (f : A → Measure B) (hf : Measurable f)
    (g : B → C) (hg : Measurable g) :
    (μ.bind f).map g = μ.bind (fun x => (f x).map g) := by
  unfold Measure.bind
  rw [← Measure.join_map_map hg, Measure.map_map (Measure.measurable_map g hg) hf]
  rfl

theorem bind_map_eq {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) (g : A → B) (hg : Measurable g)
    (f : B → Measure C) (hf : Measurable f) :
    (μ.map g).bind f = μ.bind (fun x => f (g x)) := by
  unfold Measure.bind
  rw [Measure.map_map hf hg]
  rfl

theorem bind_sum_right {ι A B : Type*} [Countable ι]
    [MeasurableSpace A] [MeasurableSpace B] (μ : Measure A) (f : ι → A → Measure B)
    (hf : ∀ i, Measurable (f i)) :
    μ.bind (fun x => Measure.sum (fun i => f i x)) = Measure.sum (fun i => μ.bind (f i)) := by
  ext s hs
  rw [Measure.bind_apply hs (measurable_measure_sum f hf).aemeasurable,
    Measure.sum_apply _ hs]
  simp_rw [Measure.sum_apply _ hs, Measure.bind_apply hs (hf _).aemeasurable]
  exact lintegral_tsum (fun i => ((Measure.measurable_coe hs).comp (hf i)).aemeasurable)

theorem measurable_euclideanPaths_joint (N : ℕ) (β : Duration) :
    Measurable (fun p : (Start N × Start N) × (Direction N → Noise) =>
      euclideanPaths N β p.1.1 p.1.2 p.2) := by
  let F (p : (Start N × Start N) × (Direction N → C(Time, ℝ))) : ContainerPath N :=
    ⟨fun t i => WithLp.toLp 2 (fun c =>
      p.1.1 i c + t.val * (p.1.2 i c - p.1.1 i c) +
        Real.sqrt (2 * β.val) * p.2 (i, c) t), by fun_prop⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun q : ((Start N × Start N) × (Direction N → C(Time, ℝ))) × Time =>
      fun i => WithLp.toLp 2 (fun c => q.1.1.1 i c + q.2.val *
        (q.1.1.2 i c - q.1.1.1 i c) + Real.sqrt (2 * β.val) * q.1.2 (i, c) q.2))
    fun_prop
  have hB : Measurable (fun p : (Start N × Start N) × (Direction N → Noise) =>
      (p.1, fun d : Direction N => bridge (p.2 d))) :=
    measurable_fst.prodMk (Measurable.of_eval
      (fun d => measurable_bridge.comp ((measurable_pi_apply d).comp measurable_snd)))
  exact hF.measurable.comp hB

theorem measurable_euclideanBridge (N : ℕ) (β : Duration) :
    Measurable (fun p : Start N × Start N => euclideanBridge N β p.1 p.2) := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  let : IsProbabilityMeasure (independentNoise N) := by unfold independentNoise; infer_instance
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have hi : Measurable (fun p : Start N × Start N =>
      (independentNoise N) ((euclideanPaths N β p.1 p.2) ⁻¹' s)) :=
    measurable_measure_prodMk_left (hs.preimage (measurable_euclideanPaths_joint N β))
  have hw : Measurable (fun p : Start N × Start N => endpointWeight N β p.1 p.2) := by
    unfold endpointWeight heatDensity
    fun_prop
  simp only [euclideanBridge, normalizedEuclideanBridge, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_euclideanPaths N β _ _) hs]
  exact hw.mul hi

theorem measurable_liftedEndpoint (N : ℕ) (L : Length) (k : Sector N) :
    Measurable (fun Y : Start N => liftedEndpoint N L Y k) :=
  (continuous_id.add (continuous_const (y := fun i : Fin N => L.val • integerVector (k i)))).measurable

theorem measurable_sectorEndpoints (N : ℕ) (L : Length) (π : Equiv.Perm (Fin N)) (k : Sector N) :
    Measurable (fun X : Start N => (X, liftedEndpoint N L (fun i => X (π i)) k)) :=
  measurable_id.prodMk ((measurable_liftedEndpoint N L k).comp
    (Measurable.of_eval (fun i => measurable_pi_apply (π i))))

theorem measurable_torusEndpoints (N : ℕ) (L : Length) (k : Sector N) :
    Measurable (fun p : Start N × Start N => (p.1, liftedEndpoint N L p.2 k)) :=
  measurable_fst.prodMk ((measurable_liftedEndpoint N L k).comp measurable_snd)

theorem measurable_sectorKernel (N : ℕ) (L : Length) (β : Duration)
    (π : Equiv.Perm (Fin N)) (k : Sector N) :
    Measurable (fun X : Start N =>
      (euclideanBridge N β X (liftedEndpoint N L (fun i => X (π i)) k)).map
        (fun x => (⟨π, π.bijective⟩, projectedPath N L x) : ContainerPath N → Sample N L)) := by
  have hm : Measurable
      (fun x : ContainerPath N => (⟨π, π.bijective⟩, projectedPath N L x) : ContainerPath N → Sample N L) :=
    measurable_const.prodMk (continuous_projectedPath N L).measurable
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [Measure.map_apply hm hs]
  have hK : Measurable (fun X : Start N =>
      euclideanBridge N β X (liftedEndpoint N L (fun i => X (π i)) k)) :=
    (measurable_euclideanBridge N β).comp
      (f := fun X : Start N => (X, liftedEndpoint N L (fun i => X (π i)) k))
      (measurable_sectorEndpoints N L π k)
  exact (Measure.measurable_coe (hm hs)).comp
    (f := fun X : Start N => euclideanBridge N β X (liftedEndpoint N L (fun i => X (π i)) k)) hK

theorem measurable_torusBridge (N : ℕ) (L : Length) (β : Duration) :
    Measurable (fun p : Start N × Start N => torusBridge N L β p.1 p.2) := by
  have hp := (continuous_projectedPath N L).measurable
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [torusBridge, Measure.sum_apply _ hs, Measure.map_apply hp hs]
  apply Measurable.tsum
  intro k
  have hK : Measurable (fun p : Start N × Start N =>
      euclideanBridge N β p.1 (liftedEndpoint N L p.2 k)) :=
    (measurable_euclideanBridge N β).comp
      (f := fun p : Start N × Start N => (p.1, liftedEndpoint N L p.2 k))
      (measurable_torusEndpoints N L k)
  exact (Measure.measurable_coe (hp hs)).comp
    (f := fun p : Start N × Start N => euclideanBridge N β p.1 (liftedEndpoint N L p.2 k)) hK

end SFLean.Full.W.PATH030
