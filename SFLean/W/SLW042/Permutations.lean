module

public import SFLean.W.SLW042.PhysicalBridges
public import SFLean.W.PATH028.Haar

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW042
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

def relabelNoise (N : ℕ) (π : Equiv.Perm (Fin N)) (ω : Direction N → Noise) :
    Direction N → Noise := fun d => ω (π d.1,d.2)

theorem relabelNoise_preserving (N : ℕ) (π : Equiv.Perm (Fin N)) :
    MeasurePreserving (relabelNoise N π) (independentNoise N) (independentNoise N) := by
  letI : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  have h := measurePreserving_piCongrLeft (fun _ : Direction N => noiseLaw)
    (π.symm.prodCongr (Equiv.refl (Fin 3)))
  convert h using 1 <;> try rfl
  funext ω d
  simp [relabelNoise, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rfl

theorem euclideanBridge_relabel (N : ℕ) (s : Duration) (Y Z : Start N)
    (π : Equiv.Perm (Fin N)) :
    (euclideanBridge N s Y Z).map (relabelPath π) =
      euclideanBridge N s (fun i => Y (π i)) (fun i => Z (π i)) := by
  have hR := (continuous_relabelPath (X := R3) π).measurable
  have hw : endpointWeight N s (fun i => Y (π i)) (fun i => Z (π i)) =
      endpointWeight N s Y Z :=
    Equiv.prod_comp π (fun i => ENNReal.ofReal (heatDensity s (Z i - Y i)))
  have hn : (normalizedEuclideanBridge N s Y Z).map (relabelPath π) =
      normalizedEuclideanBridge N s (fun i => Y (π i)) (fun i => Z (π i)) := by
    rw [normalizedEuclideanBridge, Measure.map_map hR (measurable_euclideanPaths N s Y Z)]
    have he : relabelPath π ∘ euclideanPaths N s Y Z =
        euclideanPaths N s (fun i => Y (π i)) (fun i => Z (π i)) ∘ relabelNoise N π := rfl
    rw [he, ← Measure.map_map (measurable_euclideanPaths N s _ _)
      (relabelNoise_preserving N π).measurable, (relabelNoise_preserving N π).map_eq]
    rfl
  rw [euclideanBridge, Measure.map_smul _ hR.aemeasurable, hn, euclideanBridge, hw]

def relabelSectors (N : ℕ) (π : Equiv.Perm (Fin N)) : Sector N ≃ Sector N :=
  Equiv.piCongrLeft (fun _ : Fin N => Fin 3 → ℤ) π.symm

theorem torusBridge_relabel (N : ℕ) (L : Length) (s : Duration) (Y Z : Start N)
    (π : Equiv.Perm (Fin N)) :
    (torusBridge N L s Y Z).map (relabelPath π) =
      torusBridge N L s (fun i => Y (π i)) (fun i => Z (π i)) := by
  have hP := (SFLean.Full.W.PATH012.continuous_projectedPath N L).measurable
  have hR := (continuous_relabelPath (X := Torus L) π).measurable
  have hRE := (continuous_relabelPath (X := R3) π).measurable
  rw [torusBridge, Measure.map_sum hR.aemeasurable]
  rw [← Measure.sum_comp_equiv (relabelSectors N π).symm]
  congr 1
  funext k
  dsimp only [Function.comp_def]
  rw [Measure.map_map hR hP]
  have he : relabelPath π ∘ projectedPath N L = projectedPath N L ∘ relabelPath π := rfl
  rw [he, ← Measure.map_map hP hRE, euclideanBridge_relabel]
  apply congrArg (fun V : Start N =>
    (euclideanBridge N s (fun i => Y (π i)) V).map (projectedPath N L))
  funext i
  simp [liftedEndpoint, relabelSectors, Equiv.piCongrLeft_apply_eq_cast]

theorem physical_bridge_relabel : Physical fun N _ _ _ G =>
    ∀ (s : Duration) Y Z (π : Equiv.Perm (Fin N)),
      (G.bridge s Y Z).map (relabelPath π) =
        G.bridge s (fun i => Y (π i)) (fun i => Z (π i)) := by
  constructor
  · intro N L a _ s Y Z π
    exact torusBridge_relabel N L s (representative N L Y) (representative N L Z) π
  · intro N L a Ω x₀ _ s Y Z π
    exact euclideanBridge_relabel N s Y Z π

theorem pi_relabel_preserving {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (N : ℕ) (π : Equiv.Perm (Fin N)) :
    MeasurePreserving (fun Y : Fin N → X => fun i => Y (π i))
      (Measure.pi (fun _ => μ)) (Measure.pi (fun _ => μ)) := by
  have h := measurePreserving_piCongrLeft (fun _ : Fin N => μ) π.symm
  convert h using 1 <;> try rfl
  funext Y i
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]

theorem permutationLebesgue : PermutationLebesgueStatement := by
  constructor
  · intro N L a _ π
    letI : Fact (0 < L.val) := ⟨L.property⟩
    have h := pi_relabel_preserving
      (Measure.pi (fun _ : Fin 3 => SFLean.Full.W.PATH028.circleLebesgue L)) N π
    rw [← SFLean.Full.W.PATH028.torusLebesgue_eq_pi N L] at h
    have hr := h.restrict_preimage (SFLean.Full.W.PATH013.isOpen_allowed N L a).measurableSet
    have he : (fun Y : Configuration N L => fun i => Y (π i)) ⁻¹' allowed N L a = allowed N L a := by
      ext Y
      exact allowed_relabel N L a π Y
    rw [he] at hr
    exact hr
  · intro N L a Ω x₀ h π
    letI : SigmaFinite euclideanLebesgue := by unfold euclideanLebesgue; infer_instance
    have hp := pi_relabel_preserving euclideanLebesgue N π
    have hr := hp.restrict_preimage (SFLean.Full.W.PATH013.isOpen_containerAllowed N L a Ω h.2.2.1).measurableSet
    have he : (fun Y : Start N => fun i => Y (π i)) ⁻¹' containerAllowed N L a Ω =
        containerAllowed N L a Ω := by
      ext Y
      exact containerAllowed_relabel N L a Ω π Y
    rw [he] at hr
    exact hr

end SFLean.Full.W.SLW042
