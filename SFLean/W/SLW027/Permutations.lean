module

public import SFLean.W.SLW027.BridgeFacts

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.SLW027
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

set_option maxHeartbeats 600000

variable {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]

def relabelPath (π : Equiv.Perm (Fin N)) (x : SlabPath N X) : SlabPath N X :=
  ⟨fun t i => x t (π i), by fun_prop⟩

theorem relabelPath_continuous (π : Equiv.Perm (Fin N)) :
    Continuous (relabelPath (X := X) π) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : SlabPath N X × Time => fun i => p.1 p.2 (π i))
  fun_prop

theorem containerAllowed_permute (L : Length) (a : ℝ) (Ω : Set R3)
    (π : Equiv.Perm (Fin N)) (Y : Start N) :
    (fun i => Y (π i)) ∈ containerAllowed N L a Ω ↔ Y ∈ containerAllowed N L a Ω := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · simpa using h.1 (π.symm i)
    · simpa using h.2 (π.symm i) (π.symm j) (fun h => hij (π.symm.injective h))
  · intro h
    exact ⟨fun i => h.1 (π i), fun i j hij => h.2 (π i) (π j)
      (fun h => hij (π.injective h))⟩

theorem allowed_permute (L : Length) (a : ℝ) (π : Equiv.Perm (Fin N))
    (Y : Configuration N L) :
    (fun i => Y (π i)) ∈ allowed N L a ↔ Y ∈ allowed N L a := by
  constructor
  · intro h i j hij
    simpa using h (π.symm i) (π.symm j) (fun h => hij (π.symm.injective h))
  · intro h i j hij
    exact h (π i) (π j) (fun he => hij (π.injective he))

theorem containerSurvives_permute (L : Length) (a : ℝ) (Ω : Set R3)
    (π : Equiv.Perm (Fin N)) :
    relabelPath π ⁻¹' containerSurvives N L a Ω = containerSurvives N L a Ω := by
  ext x
  exact forall_congr' fun t => containerAllowed_permute L a Ω π (x t)

theorem survives_permute (L : Length) (a : ℝ) (π : Equiv.Perm (Fin N)) :
    relabelPath π ⁻¹' survives N L a = survives N L a := by
  ext x
  exact forall_congr' fun t => allowed_permute L a π (x t)

theorem configurationLebesgue_permute (π : Equiv.Perm (Fin N)) :
    MeasurePreserving (fun Y : Start N => fun i => Y (π i))
      (configurationLebesgue N) (configurationLebesgue N) := by
  letI : SigmaFinite euclideanLebesgue := by unfold euclideanLebesgue; infer_instance
  have h := measurePreserving_piCongrLeft (fun _ : Fin N => euclideanLebesgue) π.symm
  convert h using 1 <;> try rfl
  funext Y i
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]

theorem torusLebesgue_permute (L : Length) (π : Equiv.Perm (Fin N)) :
    MeasurePreserving (fun Y : Configuration N L => fun i => Y (π i))
      (torusLebesgue N L) (torusLebesgue N L) := by
  have hc : MeasurableSet (fundamentalCube N L) := by
    simp only [fundamentalCube, setOf_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun c =>
      measurableSet_Ico.preimage (by fun_prop)
  have hp := (configurationLebesgue_permute (N := N) π).restrict_preimage hc
  have he : (fun Y : Start N => fun i => Y (π i)) ⁻¹' fundamentalCube N L =
      fundamentalCube N L := by
    ext Y
    simp only [fundamentalCube, mem_preimage, mem_setOf_eq]
    exact ⟨fun h i c => by simpa using h (π.symm i) c, fun h i c => h (π i) c⟩
  rw [he] at hp
  have hproj : Measurable (projectConfiguration N L) := by
    unfold projectConfiguration project
    fun_prop
  refine ⟨by fun_prop, ?_⟩
  rw [torusLebesgue, startLaw, Measure.map_map (by fun_prop) hproj]
  conv_rhs => rw [← hp.map_eq]
  rw [Measure.map_map hproj hp.measurable]
  rfl

def permuteNoise (π : Equiv.Perm (Fin N)) (ω : Direction N → Noise) : Direction N → Noise :=
  fun d => ω (π d.1, d.2)

theorem permuteNoise_preserving (π : Equiv.Perm (Fin N)) :
    MeasurePreserving (permuteNoise π) (independentNoise N) (independentNoise N) := by
  letI : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  have h := measurePreserving_piCongrLeft (fun _ : Direction N => noiseLaw)
    (π.symm.prodCongr (Equiv.refl (Fin 3)))
  convert h using 1 <;> try rfl
  funext ω d
  simp [permuteNoise, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rfl

theorem normalizedEuclideanBridge_permute (s : Duration) (Y Z : Start N)
    (π : Equiv.Perm (Fin N)) :
    (normalizedEuclideanBridge N s Y Z).map (relabelPath π) =
      normalizedEuclideanBridge N s (fun i => Y (π i)) (fun i => Z (π i)) := by
  have hp := permuteNoise_preserving π
  have hm := (relabelPath_continuous (X := R3) π).measurable
  unfold normalizedEuclideanBridge
  rw [Measure.map_map hm (measurable_euclideanPaths N s Y Z)]
  conv_rhs => rw [← hp.map_eq]
  rw [Measure.map_map (measurable_euclideanPaths N s _ _) hp.measurable]
  rfl

theorem euclideanBridge_permute (s : Duration) (Y Z : Start N)
    (π : Equiv.Perm (Fin N)) :
    (euclideanBridge N s Y Z).map (relabelPath π) =
      euclideanBridge N s (fun i => Y (π i)) (fun i => Z (π i)) := by
  have hw : endpointWeight N s (fun i => Y (π i)) (fun i => Z (π i)) =
      endpointWeight N s Y Z := by
    exact Equiv.prod_comp π (fun i => ENNReal.ofReal (heatDensity s (Z i - Y i)))
  rw [euclideanBridge, Measure.map_smul _
    (relabelPath_continuous (X := R3) π).measurable.aemeasurable,
    normalizedEuclideanBridge_permute, euclideanBridge, hw]

theorem container_killed_permute (L : Length) (a : ℝ) (Ω : Set R3) (hΩ : IsOpen Ω)
    (s : Duration) (Y Z : Start N) (π : Equiv.Perm (Fin N)) :
    euclideanBridge N s (fun i => Y (π i)) (fun i => Z (π i)) (containerSurvives N L a Ω) =
      euclideanBridge N s Y Z (containerSurvives N L a Ω) := by
  rw [← euclideanBridge_permute s Y Z π,
    Measure.map_apply (relabelPath_continuous π).measurable
      (containerSurvives_open N L a Ω hΩ).measurableSet,
    containerSurvives_permute]

theorem torus_killed_permute (L : Length) (a : ℝ) (s : Duration)
    (Y Z : Configuration N L) (π : Equiv.Perm (Fin N)) :
    (torusGas N L a).bridge s (fun i => Y (π i)) (fun i => Z (π i)) (survives N L a) =
      (torusGas N L a).bridge s Y Z (survives N L a) := by
  let e : Sector N ≃ Sector N := Equiv.arrowCongr π.symm (Equiv.refl (Fin 3 → ℤ))
  have he (k : Sector N) : e k = fun i => k (π i) := rfl
  have hS := (survives_open N L a).measurableSet
  have hp := projectedPath_measurable N L
  have hset : relabelPath (X := R3) π ⁻¹' (projectedPath N L ⁻¹' survives N L a) =
      projectedPath N L ⁻¹' survives N L a := by
    ext x
    change (relabelPath π (projectedPath N L x)) ∈ survives N L a ↔
      projectedPath N L x ∈ survives N L a
    exact Set.ext_iff.mp (survives_permute L a π) (projectedPath N L x)
  change (Measure.sum (fun k : Sector N =>
    (euclideanBridge N s (fun i => representative N L Y (π i))
      (liftedEndpoint N L (fun i => representative N L Z (π i)) k)).map
        (projectedPath N L))) _ = _
  simp only [Measure.sum_apply _ hS, torusGas, torusBridge]
  rw [← e.tsum_eq (fun k : Sector N =>
    ((euclideanBridge N s (fun i => representative N L Y (π i))
      (liftedEndpoint N L (fun i => representative N L Z (π i)) k)).map
        (projectedPath N L)) (survives N L a))]
  apply tsum_congr
  intro k
  simp only [Measure.map_apply hp hS, he]
  change euclideanBridge N s (fun i => representative N L Y (π i))
    (fun i => liftedEndpoint N L (representative N L Z) k (π i)) _ = _
  rw [← euclideanBridge_permute s (representative N L Y)
    (liftedEndpoint N L (representative N L Z) k) π,
    Measure.map_apply (relabelPath_continuous π).measurable (hS.preimage hp), hset]

theorem rawSlab_mass (G : Gas N X) (s : Duration) (Y Z : Config N X) :
    kernelMass G s (Y,Z) = (N.factorial : ℝ≥0∞)⁻¹ *
      ∑ π : Equiv.Perm (Fin N), G.bridge s Y (fun i => Z (π i)) G.survival := by
  simp only [kernelMass, rawSlab, Measure.smul_apply, smul_eq_mul,
    Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
  simp only [preimage_univ, Measure.restrict_apply_univ]

theorem kernelMass_first_permute (G : Gas N X) (s : Duration)
    (hperm : ∀ (Y Z : Config N X) (π : Equiv.Perm (Fin N)),
      G.bridge s (fun i => Y (π i)) (fun i => Z (π i)) G.survival =
        G.bridge s Y Z G.survival)
    (Y Z : Config N X) (π : Equiv.Perm (Fin N)) :
    kernelMass G s ((fun i => Y (π i)), Z) = kernelMass G s (Y,Z) := by
  simp only [rawSlab_mass]
  congr 1
  calc
    _ = ∑ σ : Equiv.Perm (Fin N),
        G.bridge s Y (fun i => Z ((σ * π.symm) i)) G.survival := by
      apply Finset.sum_congr rfl
      intro σ _
      simpa using hperm Y (fun i => Z ((σ * π.symm) i)) π
    _ = _ := Equiv.sum_comp (Equiv.mulRight π.symm)
      (fun σ : Equiv.Perm (Fin N) => G.bridge s Y (fun i => Z (σ i)) G.survival)

theorem container_cut_permute (L : Length) (a : ℝ) (Ω : Set R3) (x₀ : R3)
    (hΩ : IsOpen Ω) (π : Equiv.Perm (Fin N)) :
    MeasurePreserving (fun Y : Start N => fun i => Y (π i))
      (cutMeasure (containerGas N L a Ω x₀)) (cutMeasure (containerGas N L a Ω x₀)) := by
  have h := (configurationLebesgue_permute π).restrict_preimage
    (containerAllowed_open N L a Ω hΩ).measurableSet
  simpa only [cutMeasure, containerGas,
    show (fun Y : Start N => fun i => Y (π i)) ⁻¹' containerAllowed N L a Ω =
      containerAllowed N L a Ω from Set.ext fun Y => containerAllowed_permute L a Ω π Y] using h

theorem torus_cut_permute (L : Length) (a : ℝ) (π : Equiv.Perm (Fin N)) :
    MeasurePreserving (fun Y : Configuration N L => fun i => Y (π i))
      (cutMeasure (torusGas N L a)) (cutMeasure (torusGas N L a)) := by
  have hop : IsOpen (allowed N L a) := by
    rw [(OAIBridge.configuration_path_correspondence N L a).1]
    exact OAI.HardSphere.isOpen_allowed N L a
  have h := (torusLebesgue_permute L π).restrict_preimage hop.measurableSet
  simpa only [cutMeasure, torusGas,
    show (fun Y : Configuration N L => fun i => Y (π i)) ⁻¹' allowed N L a =
      allowed N L a from Set.ext fun Y => allowed_permute L a π Y] using h

end SFLean.Full.W.SLW027
