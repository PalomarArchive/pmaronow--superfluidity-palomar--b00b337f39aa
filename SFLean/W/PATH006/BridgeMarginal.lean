module

public import SFLean.W.PATH006.AreaGeometry
public import SFLean.Full.Defs.Paths.OAIBridge
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.W.PATH006
open SFLean.Full.Defs.Paths

def particleNoise (N : ℕ) (i : Fin N) (ω : Direction N → Noise) : Direction 1 → Noise :=
  fun d => ω (i, d.2)

theorem measurable_particleNoise (N : ℕ) (i : Fin N) : Measurable (particleNoise N i) := by
  unfold particleNoise
  fun_prop

theorem particleNoise_law (N : ℕ) (i : Fin N) :
    (independentNoise N).map (particleNoise N i) = independentNoise 1 := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  have hinj : Function.Injective (fun d : Direction 1 => (i, d.2)) := by
    intro d e h
    have hs : d.2 = e.2 := congrArg (fun z : Fin N × Fin 3 => z.2) h
    exact Prod.ext (Subsingleton.elim _ _) hs
  change (Measure.pi (fun _ : Direction N => noiseLaw)).map
    (fun (ω : Direction N → Noise) (d : Direction 1) => ω (i, d.2)) =
      Measure.pi (fun _ : Direction 1 => noiseLaw)
  simpa only [Measure.infinitePi_eq_pi] using
    (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Direction N => noiseLaw) hinj)

theorem particle_bridge (N : ℕ) (β : Duration) (X Y : Start N) (i : Fin N) :
    (normalizedEuclideanBridge N β X Y).map (fun z => containerParticlePath N z i) =
      singleBridge β (X i) (Y i) := by
  unfold singleBridge normalizedEuclideanBridge
  rw [Measure.map_map (continuous_particle N i).measurable
    (measurable_euclideanPaths N β X Y)]
  rw [Measure.map_map (continuous_particle 1 0).measurable
    (measurable_euclideanPaths 1 β (fun _ => X i) (fun _ => Y i))]
  rw [← particleNoise_law N i, Measure.map_map]
  · rfl
  · exact (continuous_particle 1 0).measurable.comp
      (measurable_euclideanPaths 1 β (fun _ => X i) (fun _ => Y i))
  · exact measurable_particleNoise N i

theorem particle_lintegral (N : ℕ) (β : Duration) (X Y : Start N) (i : Fin N)
    (F : C(Time, R3) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F (containerParticlePath N z i) ∂normalizedEuclideanBridge N β X Y) =
      ∫⁻ z, F z ∂singleBridge β (X i) (Y i) := by
  rw [← particle_bridge N β X Y i,
    lintegral_map hF (continuous_particle N i).measurable]

theorem particle_ae (N : ℕ) (β : Duration) (X Y : Start N) (i : Fin N)
    (P : C(Time, R3) → Prop) (hP : ∀ᵐ z ∂singleBridge β (X i) (Y i), P z) :
    ∀ᵐ z ∂normalizedEuclideanBridge N β X Y, P (containerParticlePath N z i) := by
  rw [← particle_bridge N β X Y i] at hP
  exact ae_of_ae_map (continuous_particle N i).measurable.aemeasurable hP

theorem measurable_parametric_map {α γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ : Measure γ) [SFinite μ] (F : α × γ → δ) (hF : Measurable F) :
    Measurable (fun x => μ.map (fun y => F (x, y))) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  change Measurable (fun x => (μ.map (fun y => F (x, y))) s)
  have heq (x : α) : (μ.map (fun y => F (x, y))) s = μ ((fun y => F (x, y)) ⁻¹' s) :=
    Measure.map_apply (hF.comp measurable_prodMk_left) hs
  simp_rw [heq]
  exact measurable_measure_prodMk_left (hs.preimage hF)

theorem measurable_joint_paths (N : ℕ) (β : Duration) :
    Measurable (fun p : (Start N × Start N) × (Direction N → Noise) =>
      euclideanPaths N β p.1.1 p.1.2 p.2) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  apply Measurable.of_eval
  intro i
  change Measurable (fun p : (Start N × Start N) × (Direction N → Noise) =>
    WithLp.toLp 2 (fun c => p.1.1 i c + t.val * (p.1.2 i c - p.1.1 i c) +
      Real.sqrt (2 * β.val) * bridge (p.2 (i,c)) t))
  apply (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp
  apply Measurable.of_eval
  intro c
  have hb : Measurable (fun p : (Start N × Start N) × (Direction N → Noise) =>
      bridge (p.2 (i,c)) t) :=
    (ContinuousMap.measurable_eval t).comp
      (measurable_bridge.comp ((measurable_pi_apply (i,c)).comp measurable_snd))
  fun_prop

theorem measurable_normalized_bridge (N : ℕ) (β : Duration) :
    Measurable (fun p : Start N × Start N => normalizedEuclideanBridge N β p.1 p.2) := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  let : IsProbabilityMeasure (independentNoise N) := by unfold independentNoise; infer_instance
  exact measurable_parametric_map (independentNoise N) _ (measurable_joint_paths N β)

theorem continuous_heatDensity (β : Duration) : Continuous (heatDensity β) := by
  unfold heatDensity
  fun_prop

theorem measurable_endpointWeight (N : ℕ) (β : Duration) :
    Measurable (fun p : Start N × Start N => endpointWeight N β p.1 p.2) := by
  apply Finset.measurable_prod
  intro i _
  exact (continuous_heatDensity β).measurable.comp
    ((measurable_pi_apply i).comp measurable_snd |>.sub
      ((measurable_pi_apply i).comp measurable_fst)) |>.ennreal_ofReal

theorem measurable_euclidean_bridge (N : ℕ) (β : Duration) :
    Measurable (fun p : Start N × Start N => euclideanBridge N β p.1 p.2) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  exact (measurable_endpointWeight N β).mul
    ((Measure.measurable_coe hs).comp (measurable_normalized_bridge N β))

theorem measurable_sector_kernel (N : ℕ) (β : Duration) (π : Equiv.Perm (Fin N)) :
    Measurable (fun X : Start N => (euclideanBridge N β X (fun i => X (π i))).map
      (fun x => ((⟨π, π.bijective⟩ : PermCode N), x))) := by
  have hp : Measurable (fun X : Start N => (X, fun i : Fin N => X (π i))) := by
    exact measurable_id.prodMk (Measurable.of_eval fun i => measurable_pi_apply (π i))
  have he : Measurable (fun X : Start N => euclideanBridge N β X (fun i => X (π i))) := by
    change Measurable ((fun p : Start N × Start N => euclideanBridge N β p.1 p.2) ∘
      (fun X : Start N => (X, fun i : Fin N => X (π i))))
    exact (measurable_euclidean_bridge N β).comp hp
  change Measurable ((fun μ : Measure (ContainerPath N) => μ.map
    (fun x => ((⟨π, π.bijective⟩ : PermCode N), x))) ∘
      (fun X : Start N => euclideanBridge N β X (fun i => X (π i))))
  exact (Measure.measurable_map
    (fun x : ContainerPath N => ((⟨π, π.bijective⟩ : PermCode N), x))
    measurable_prodMk_left).comp he

theorem ae_bind_of_ae {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (μ : Measure α) (κ : α → Measure γ) (hκ : AEMeasurable κ μ) (P : γ → Prop)
    (hP : MeasurableSet {y | P y}) (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂κ x, P y) :
    ∀ᵐ y ∂μ.bind κ, P y := by
  rw [ae_iff]
  change (μ.bind κ) {y | P y}ᶜ = 0
  rw [Measure.bind_apply hP.compl hκ]
  apply lintegral_eq_zero_of_ae_eq_zero
  exact h.mono fun _ hx => ae_iff.mp hx

theorem lintegral_bind_lt_top_of_bound {α γ : Type*}
    [MeasurableSpace α] [MeasurableSpace γ] (μ : Measure α) (κ : α → Measure γ)
    (hκ : AEMeasurable κ μ)
    (F : γ → ℝ≥0∞) (C : ℝ≥0∞) (hC : C ≠ ⊤) (hμ : μ univ ≠ ⊤)
    (h : ∀ᵐ x ∂μ, (∫⁻ y, F y ∂κ x) ≤ C) :
    (∫⁻ y, F y ∂μ.bind κ) < ⊤ := by
  apply lt_of_le_of_lt (Measure.lintegral_bind_le F μ hκ)
  apply lt_of_le_of_lt (lintegral_mono_ae h)
  simpa only [lintegral_const] using ENNReal.mul_lt_top hC.lt_top hμ.lt_top

end SFLean.Full.W.PATH006
