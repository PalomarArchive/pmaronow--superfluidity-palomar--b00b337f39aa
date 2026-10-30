module

public import SFLean.W.SLW015.Motion
public import SFLean.W.PATH028.Haar

@[expose] public section

set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.SLW015

open SFLean.Full.Defs.Paths SFLean.Full.Slabs

attribute [local irreducible] euclideanBridge torusBridge normalizedEuclideanBridge

theorem map_bind_measure {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) {K : A → Measure B} (hK : Measurable K)
    {f : B → C} (hf : Measurable f) :
    (μ.bind K).map f = μ.bind (fun a => (K a).map f) := by
  unfold Measure.bind
  rw [← Measure.join_map_map hf, Measure.map_map (Measure.measurable_map f hf) hK]
  rfl

theorem terminal_map_density {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) {K : A → Measure B} (hK : Measurable K)
    {f : B → A} (hf : Measurable f)
    (hterminal : ∀ a, ∀ᵐ x ∂K a, f x = a) :
    (μ.bind K).map f = μ.withDensity (fun a => K a univ) := by
  have hmap (a : A) : (K a).map f = (K a univ) • Measure.dirac a := by
    rw [Measure.map_congr (hterminal a), Measure.map_const]
  rw [map_bind_measure μ hK hf]
  simp_rw [hmap]
  have hw : Measurable (fun a => K a univ) := (Measure.measurable_coe MeasurableSet.univ).comp hK
  rw [← PATH018.bind_density μ hw Measure.measurable_dirac, Measure.bind_dirac]

theorem project_lifted (N : ℕ) (L : Length) (Y : Start N) (k : Sector N) :
    projectConfiguration N L (liftedEndpoint N L Y k) = projectConfiguration N L Y := by
  funext i c
  exact PATH010.coe_lattice_shift L (Y i c) (k i c)

theorem measurable_torus_row (N : ℕ) (L : Length) (δ : Duration) (X : Start N) :
    Measurable (fun Z : Configuration N L => torusBridge N L δ X (representative N L Z)) :=
  ((PATH024.measurable_torusBridge PATH024.measurable_euclideanBridge N L δ).of_uncurry_left).comp
    (PATH024.measurable_representative N L)

theorem torus_row_integral (N : ℕ) (L : Length) (δ : Duration) (X : Start N)
    (B : Set (ConfigurationPath N L)) (hB : MeasurableSet B) :
    (∫⁻ Z, torusBridge N L δ X (representative N L Z) B ∂torusLebesgue N L) =
      ∫⁻ Z, euclideanBridge N δ X Z (projectedPath N L ⁻¹' B) ∂configurationLebesgue N := by
  have hp := (PATH024.continuous_projectedPath N L).measurable
  have hq := (PATH024.continuous_projectConfiguration N L).measurable
  have hE : Measurable (fun Z => euclideanBridge N δ X Z (projectedPath N L ⁻¹' B)) :=
    (Measure.measurable_coe (hp hB)).comp (measurable_euclidean_bridge N δ).of_uncurry_left
  have ht : Measurable (fun Z : Configuration N L =>
      torusBridge N L δ X (representative N L Z) B) :=
    (Measure.measurable_coe hB).comp (measurable_torus_row N L δ X)
  rw [torusLebesgue, lintegral_map ht hq]
  have hr (Z : Start N) : torusBridge N L δ X
      (representative N L (projectConfiguration N L Z)) = torusBridge N L δ X Z :=
    PATH010.BridgeRepresentativeStatement_holds N L δ X _ X Z rfl
      (PATH024.project_representative N L _)
  simp_rw [hr]
  simp only [torusBridge, Measure.sum_apply _ hB, Measure.map_apply hp hB]
  have hterm (k : Sector N) : Measurable (fun Z : Start N =>
      euclideanBridge N δ X (liftedEndpoint N L Z k) (projectedPath N L ⁻¹' B)) :=
    hE.comp (by unfold liftedEndpoint; fun_prop)
  rw [lintegral_tsum (fun k => (hterm k).aemeasurable)]
  exact (PATH012.lintegral_configuration_tiling N L _ hE).symm

theorem torus_from_bridges (N : ℕ) (L : Length) (δ : Duration) (X : Start N) :
    (torusLebesgue N L).bind (fun Z => torusBridge N L δ X (representative N L Z)) =
      ((configurationLebesgue N).bind (fun Z => euclideanBridge N δ X Z)).map
        (projectedPath N L) := by
  ext B hB
  have hp := (PATH024.continuous_projectedPath N L).measurable
  rw [Measure.bind_apply hB (measurable_torus_row N L δ X).aemeasurable,
    Measure.map_apply hp hB, Measure.bind_apply (hp hB)
      (measurable_euclidean_bridge N δ).of_uncurry_left.aemeasurable]
  exact torus_row_integral N L δ X B hB

theorem torus_terminal (N : ℕ) (L : Length) (δ : Duration) (X Y : Start N) :
    ∀ᵐ x ∂torusBridge N L δ X Y, x oneTime = projectConfiguration N L Y := by
  rw [torusBridge, Measure.ae_sum_iff]
  intro k
  have hp := (PATH024.continuous_projectedPath N L).measurable
  apply (ae_map_iff hp.aemeasurable
    (measurableSet_eq_fun (ContinuousMap.measurable_eval oneTime) measurable_const)).2
  have he : ∀ᵐ x ∂euclideanBridge N δ X (liftedEndpoint N L Y k),
      x oneTime = liftedEndpoint N L Y k := by
    unfold euclideanBridge
    exact Measure.ae_smul_measure ((OAIBridge.euclidean_endpoint N δ X _).2.mono
      (fun _ hx => hx.2)) _
  filter_upwards [he] with x hx
  change projectConfiguration N L (x oneTime) = projectConfiguration N L Y
  rw [hx, project_lifted]

theorem euclidean_terminal_density (N : ℕ) (δ : Duration) (X : Start N) :
    ((configurationLebesgue N).bind (fun Z => euclideanBridge N δ X Z)).map
      (fun x => x oneTime) =
      (configurationLebesgue N).withDensity (endpointWeight N δ X) := by
  have he (Z : Start N) : ∀ᵐ x ∂euclideanBridge N δ X Z, x oneTime = Z := by
    unfold euclideanBridge
    exact Measure.ae_smul_measure ((OAIBridge.euclidean_endpoint N δ X Z).2.mono
      (fun _ hx => hx.2)) _
  rw [terminal_map_density _ (measurable_euclidean_bridge N δ).of_uncurry_left
    (ContinuousMap.measurable_eval oneTime) he]
  simp_rw [euclidean_mass]

theorem projected_heat_density (N : ℕ) (L : Length) (δ : Duration) (X : Start N) :
    ((configurationLebesgue N).withDensity (endpointWeight N δ X)).map
      (projectConfiguration N L) =
      (torusLebesgue N L).withDensity
        (fun Z => torusBridge N L δ X (representative N L Z) univ) := by
  have hp := (PATH024.continuous_projectedPath N L).measurable
  have hq := (PATH024.continuous_projectConfiguration N L).measurable
  have he (Z : Configuration N L) : ∀ᵐ x ∂torusBridge N L δ X (representative N L Z),
      x oneTime = Z := by
    simpa only [PATH024.project_representative] using torus_terminal N L δ X (representative N L Z)
  have h := congrArg (fun μ : Measure (ConfigurationPath N L) => μ.map (fun x => x oneTime))
    (torus_from_bridges N L δ X)
  rw [terminal_map_density _ (measurable_torus_row N L δ X)
    (ContinuousMap.measurable_eval oneTime) he,
    Measure.map_map (ContinuousMap.measurable_eval oneTime) hp] at h
  rw [← euclidean_terminal_density N δ X,
    Measure.map_map hq (ContinuousMap.measurable_eval oneTime)]
  exact h.symm

end SFLean.Full.W.SLW015
