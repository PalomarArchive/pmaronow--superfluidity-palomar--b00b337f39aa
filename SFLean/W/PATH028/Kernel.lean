module

public import SFLean.W.PATH028.Geometry

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.PATH028
open SFLean.Full.Defs.Paths SFLean.Full.Winding

def shiftStart (N : ℕ) (v : R3) (X : Start N) : Start N := fun i => X i + v

def translatedPath (N : ℕ) (L : Length) (v : R3) (x : ConfigurationPath N L) :
    ConfigurationPath N L :=
  ⟨fun t => translate N L v (x t), (continuous_translate N L v).comp x.continuous⟩

theorem translatedPath_survives (N : ℕ) (L : Length) (a : ℝ) (v : R3)
    (x : ConfigurationPath N L) :
    translatedPath N L v x ∈ survives N L a ↔ x ∈ survives N L a := by
  simp only [survives, mem_ofPred_eq, translatedPath, ContinuousMap.coe_mk, allowed_translate]

theorem projectedPath_measurable (N : ℕ) (L : Length) : Measurable (projectedPath N L) := by
  apply Continuous.measurable
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ContainerPath N × Time => projectConfiguration N L (p.1 p.2))
  unfold projectConfiguration project
  fun_prop

theorem euclideanPaths_shift (N : ℕ) (β : Duration) (X Y : Start N)
    (v : R3) (ω : Direction N → Noise) (t : Time) (i : Fin N) :
    euclideanPaths N β (shiftStart N v X) (shiftStart N v Y) ω t i =
      euclideanPaths N β X Y ω t i + v := by
  ext c
  change X i c + v c + t.val * (Y i c + v c - (X i c + v c)) +
    Real.sqrt (2 * β.val) * bridge (ω (i,c)) t =
      (X i c + t.val * (Y i c - X i c) +
        Real.sqrt (2 * β.val) * bridge (ω (i,c)) t) + v c
  ring

theorem projected_euclideanPaths_shift (N : ℕ) (L : Length) (β : Duration)
    (X Y : Start N) (v : R3) (ω : Direction N → Noise) :
    projectedPath N L (euclideanPaths N β (shiftStart N v X) (shiftStart N v Y) ω) =
      translatedPath N L v (projectedPath N L (euclideanPaths N β X Y ω)) := by
  ext t i c
  change ((euclideanPaths N β (shiftStart N v X) (shiftStart N v Y) ω t i c : ℝ) :
    AddCircle L.val) =
    ((euclideanPaths N β X Y ω t i c : ℝ) : AddCircle L.val) + (v c : AddCircle L.val)
  rw [euclideanPaths_shift]
  rfl

theorem endpointWeight_shift (N : ℕ) (β : Duration) (X Y : Start N) (v : R3) :
    endpointWeight N β (shiftStart N v X) (shiftStart N v Y) =
      endpointWeight N β X Y := by
  simp [endpointWeight, shiftStart]

theorem liftedEndpoint_shift (N : ℕ) (L : Length) (Y : Start N)
    (v : R3) (k : Sector N) :
    liftedEndpoint N L (shiftStart N v Y) k = shiftStart N v (liftedEndpoint N L Y k) := by
  ext i c
  simp only [liftedEndpoint, shiftStart, PiLp.add_apply]
  abel

theorem lifted_survival_mass_shift (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (X Y : Start N) (v : R3) :
    ((euclideanBridge N β (shiftStart N v X) (shiftStart N v Y)).map (projectedPath N L))
        (survives N L a) =
      ((euclideanBridge N β X Y).map (projectedPath N L)) (survives N L a) := by
  have hs := (isOpen_survives N L a).measurableSet
  have hp := projectedPath_measurable N L
  rw [Measure.map_apply hp hs, Measure.map_apply hp hs]
  simp only [euclideanBridge, Measure.smul_apply, smul_eq_mul, endpointWeight_shift,
    normalizedEuclideanBridge]
  rw [Measure.map_apply (measurable_euclideanPaths N β _ _) (hp hs),
    Measure.map_apply (measurable_euclideanPaths N β _ _) (hp hs)]
  congr 1
  apply congrArg (independentNoise N)
  apply Set.ext
  intro ω
  change (projectedPath N L
    (euclideanPaths N β (shiftStart N v X) (shiftStart N v Y) ω) ∈ survives N L a) ↔
      projectedPath N L (euclideanPaths N β X Y ω) ∈ survives N L a
  rw [projected_euclideanPaths_shift, translatedPath_survives]

theorem torus_survival_mass_shift (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (X Y : Start N) (v : R3) :
    torusBridge N L β (shiftStart N v X) (shiftStart N v Y) (survives N L a) =
      torusBridge N L β X Y (survives N L a) := by
  rw [torusBridge, torusBridge,
    Measure.sum_apply _ (isOpen_survives N L a).measurableSet,
    Measure.sum_apply _ (isOpen_survives N L a).measurableSet]
  apply tsum_congr
  intro k
  rw [liftedEndpoint_shift]
  exact lifted_survival_mass_shift N L a β X (liftedEndpoint N L Y k) v

theorem project_representative (N : ℕ) (L : Length) (X : Configuration N L) :
    projectConfiguration N L (representative N L X) = X := by
  ext i c
  exact (QuotientAddGroup.equivIcoMod L.property 0).symm_apply_apply (X i c)

theorem project_shiftStart (N : ℕ) (L : Length) (X : Start N) (v : R3) :
    projectConfiguration N L (shiftStart N v X) =
      translate N L v (projectConfiguration N L X) := by
  rfl

theorem killedKernel_translate (hrep : BridgeRepresentativeStatement)
    (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (v : R3) (X Y : Configuration N L) :
    killedKernel N L a β (translate N L v X) (translate N L v Y) =
      killedKernel N L a β X Y := by
  unfold killedKernel
  rw [hrep N L β (representative N L (translate N L v X))
    (representative N L (translate N L v Y))
    (shiftStart N v (representative N L X)) (shiftStart N v (representative N L Y))
    (by rw [project_shiftStart, project_representative, project_representative])
    (by rw [project_shiftStart, project_representative, project_representative])]
  exact torus_survival_mass_shift N L a β _ _ v

theorem KernelTranslationStatement_holds : KernelTranslationStatement := by
  intro hrep N L a β v X Y
  unfold symmetrizedKernel
  apply congrArg (fun z : ℝ≥0∞ => (N.factorial : ℝ≥0∞)⁻¹ * z)
  exact Finset.sum_congr rfl
    (fun π _ => killedKernel_translate hrep N L a β v X (fun i => Y (π i)))

end SFLean.Full.W.PATH028
