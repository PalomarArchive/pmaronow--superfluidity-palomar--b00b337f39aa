module

public import SFLean.W.SLW015.TorusMixture

@[expose] public section

set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.SLW015

open SFLean.Full.Defs.Paths SFLean.Full.Slabs

attribute [local irreducible] euclideanBridge torusBridge normalizedEuclideanBridge

def torusMotion (N : ℕ) (L : Length) (δ : Duration) (X : Configuration N L)
    (w : MotionNoise N) : ConfigurationPath N L :=
  OAI.HardSphere.freeTrajectory N L δ.val w X

theorem continuous_torusMotion (N : ℕ) (L : Length) (δ : Duration) :
    Continuous (fun p : Configuration N L × MotionNoise N => torusMotion N L δ p.1 p.2) :=
  (OAI.HardSphere.freeTrajectory_continuous N L δ.val).comp continuous_swap

theorem projected_motion (N : ℕ) (L : Length) (δ : Duration) (X : Start N)
    (w : MotionNoise N) :
    projectedPath N L (euclideanMotion N δ X w) =
      torusMotion N L δ (projectConfiguration N L X) w := by
  ext u i c
  change ((X i c + Real.sqrt (2 * δ.val) * w (i,c) u : ℝ) : AddCircle L.val) =
    (X i c : AddCircle L.val) + ((Real.sqrt (2 * δ.val) * w (i,c) u : ℝ) : AddCircle L.val)
  exact AddCircle.coe_add (p := L.val) (X i c) (Real.sqrt (2 * δ.val) * w (i,c) u)

theorem torus_motion_from_bridges (N : ℕ) (L : Length) (δ : Duration)
    (X : Configuration N L) :
    (torusLebesgue N L).bind (fun Y => (torusGas N L 1).bridge δ X Y) =
      (OAI.HardSphere.coordinateWiener N).map (torusMotion N L δ X) := by
  change (torusLebesgue N L).bind
    (fun Y => torusBridge N L δ (representative N L X) (representative N L Y)) = _
  rw [torus_from_bridges, motion_from_bridges,
    Measure.map_map (PATH024.continuous_projectedPath N L).measurable
      (continuous_euclideanMotion N δ).measurable.of_uncurry_left]
  congr 1
  funext w
  simpa only [Function.comp_def, PATH024.project_representative] using
    projected_motion N L δ (representative N L X) w

theorem torus_zero_heat (N : ℕ) (L : Length) (δ : Duration) :
    ((configurationLebesgue N).withDensity (endpointWeight N δ 0)).map
      (projectConfiguration N L) =
      (torusLebesgue N L).withDensity (fun Z => (torusGas N L 1).bridge δ 0 Z univ) := by
  rw [projected_heat_density]
  congr 1
  funext Z
  apply congrArg (fun μ : Measure (ConfigurationPath N L) => μ univ)
  exact PATH010.BridgeRepresentativeStatement_holds N L δ 0 (representative N L Z)
    (representative N L 0) (representative N L Z)
    (by rw [PATH024.project_representative]; rfl)
    rfl

theorem torus_mass_formula (N : ℕ) (L : Length) (δ : Duration) (X Y : Start N) :
    torusBridge N L δ X Y univ = ∑' k : Sector N,
      endpointWeight N δ X (liftedEndpoint N L Y k) := by
  rw [torusBridge, Measure.sum_apply _ MeasurableSet.univ]
  apply tsum_congr
  intro k
  rw [Measure.map_apply (PATH024.continuous_projectedPath N L).measurable MeasurableSet.univ,
    preimage_univ, euclidean_mass]

theorem torus_mass_difference (N : ℕ) (L : Length) (δ : Duration) (X Y : Start N) :
    torusBridge N L δ X Y univ = torusBridge N L δ 0 (Y-X) univ := by
  rw [torus_mass_formula, torus_mass_formula]
  apply tsum_congr
  intro k
  unfold endpointWeight
  apply Finset.prod_congr rfl
  intro i hi
  congr 2
  ext c
  change Y i c + L.val * (k i c : ℝ) - X i c =
    (Y i c - X i c) + L.val * (k i c : ℝ) - 0
  ring

theorem project_sub (N : ℕ) (L : Length) (X Y : Start N) :
    projectConfiguration N L (X-Y) = projectConfiguration N L X - projectConfiguration N L Y := by
  funext i c
  exact AddCircle.coe_sub (p := L.val) (X i c) (Y i c)

theorem physical_torus_mass_difference (N : ℕ) (L : Length) (δ : Duration)
    (X Y : Configuration N L) :
    (torusGas N L 1).bridge δ X Y univ =
      (torusGas N L 1).bridge δ 0 (Y-X) univ := by
  change torusBridge N L δ (representative N L X) (representative N L Y) univ = _
  rw [torus_mass_difference]
  apply congrArg (fun μ : Measure (ConfigurationPath N L) => μ univ)
  apply PATH010.BridgeRepresentativeStatement_holds N L δ
    0 (representative N L Y - representative N L X)
    (representative N L 0) (representative N L (Y-X))
  · rw [PATH024.project_representative]
    rfl
  · rw [project_sub, PATH024.project_representative, PATH024.project_representative,
      PATH024.project_representative]

theorem torus_heat_probability (N : ℕ) (L : Length) (δ : Duration) :
    IsProbabilityMeasure ((torusLebesgue N L).withDensity
      (fun Z => (torusGas N L 1).bridge δ 0 Z univ)) := by
  rw [← torus_zero_heat]
  let := euclidean_heat_probability N δ 0
  infer_instance

theorem torus_spatial_invariant (N : ℕ) (L : Length) :
    (torusLebesgue N L).IsAddRightInvariant := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  rw [PATH028.torusLebesgue_eq_pi]
  change (Measure.pi (fun _ : Fin N => Measure.pi
    (fun _ : Fin 3 => PATH028.circleLebesgue L))).IsAddRightInvariant
  refine ⟨fun Z => ?_⟩
  exact (measurePreserving_pi _ _ (fun i : Fin N =>
    measurePreserving_pi _ _ (fun c : Fin 3 =>
      measurePreserving_add_right (PATH028.circleLebesgue L) (Z i c)))).map_eq

theorem torus_spatial_finite (N : ℕ) (L : Length) : IsFiniteMeasure (torusLebesgue N L) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  rw [PATH028.torusLebesgue_eq_pi]
  change IsFiniteMeasure (Measure.pi (fun _ : Fin N => Measure.pi
    (fun _ : Fin 3 => PATH028.circleLebesgue L)))
  infer_instance

end SFLean.Full.W.SLW015
