module

public import SFLean.Full.Slabs.Refinements
public import SFLean.W.PATH011.KilledSymmetry
public import SFLean.W.PATH013.Domains

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW039
open SFLean.Full.Defs.Paths SFLean.Full.Slabs SFLean.Full.W.PATH011

theorem kernelMass_eq_sum {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (G : Gas N X) (s : Duration) (Y Z : Config N X) :
    kernelMass G s (Y,Z) = (N.factorial : ℝ≥0∞)⁻¹ *
      ∑ π : Equiv.Perm (Fin N), G.bridge s Y (fun i => Z (π i)) G.survival := by
  classical
  simp only [kernelMass, rawSlab, Measure.smul_apply, smul_eq_mul,
    Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  apply congrArg ((N.factorial : ℝ≥0∞)⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro π _
  rw [Measure.map_apply (measurable_const.prodMk measurable_id :
    Measurable (fun x : SlabPath N X => ((⟨π, π.bijective⟩, x) : Slab N X))) MeasurableSet.univ]
  simp only [preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]

theorem kernelMass_symmetries {N : ℕ} {X : Type}
    [TopologicalSpace X] [MeasurableSpace X] (G : Gas N X) (s : Duration)
    (hrev : ∀ Y Z, G.bridge s Y Z G.survival = G.bridge s Z Y G.survival)
    (hperm : ∀ (Y Z) (π : Equiv.Perm (Fin N)),
      G.bridge s (fun i => Y (π i)) (fun i => Z (π i)) G.survival =
        G.bridge s Y Z G.survival)
    (Y Z : Config N X) (π : Equiv.Perm (Fin N)) :
    kernelMass G s (Y,Z) = kernelMass G s (Z,Y) ∧
    kernelMass G s (Y, fun i => Z (π i)) = kernelMass G s (Y,Z) := by
  classical
  constructor
  · rw [kernelMass_eq_sum, kernelMass_eq_sum]
    apply congrArg ((N.factorial : ℝ≥0∞)⁻¹ * ·)
    refine Fintype.sum_equiv (Equiv.symmEquiv (Fin N) (Fin N)) _ _ ?_
    intro σ
    calc
      G.bridge s Y (fun i => Z (σ i)) G.survival =
          G.bridge s (fun i => Z (σ i)) Y G.survival := hrev _ _
      _ = G.bridge s (fun i => Z (σ (σ.symm i)))
          (fun i => Y (σ.symm i)) G.survival := (hperm _ _ σ.symm).symm
      _ = G.bridge s Z (fun i => Y (σ.symm i)) G.survival := by
        simp only [Equiv.apply_symm_apply]
  · rw [kernelMass_eq_sum, kernelMass_eq_sum]
    apply congrArg ((N.factorial : ℝ≥0∞)⁻¹ * ·)
    exact Fintype.sum_equiv (Equiv.mulLeft π) _ _ (fun _ => rfl)

theorem containerAllowed_permute (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (π : Equiv.Perm (Fin N)) (X : Start N) :
    (fun i => X (π i)) ∈ containerAllowed N L a Ω ↔ X ∈ containerAllowed N L a Ω := by
  constructor
  · intro h
    constructor
    · intro i
      simpa only [π.apply_symm_apply] using h.1 (π.symm i)
    · intro i j hij
      simpa only [π.apply_symm_apply] using
        h.2 (π.symm i) (π.symm j) (π.symm.injective.ne hij)
  · intro h
    exact ⟨fun i => h.1 (π i), fun i j hij => h.2 (π i) (π j) (π.injective.ne hij)⟩

theorem affinePaths_reverse (N : ℕ) (s : Duration) (X Y : Start N)
    (b : BridgeCoordinates N) (t : Time) :
    affinePaths N s Y X (reverseCoordinates N b) t =
      affinePaths N s X Y b (OAI.HardSphere.Wiener.reverseTime t) := by
  ext i c
  change Y i c + t.val * (X i c - Y i c) +
      Real.sqrt (2 * s.val) * b (i,c) (OAI.HardSphere.Wiener.reverseTime t) =
    X i c + (1 - t.val) * (Y i c - X i c) +
      Real.sqrt (2 * s.val) * b (i,c) (OAI.HardSphere.Wiener.reverseTime t)
  ring

def containerSurvivalMass (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (s : Duration) (X Y : Start N) : ℝ≥0∞ :=
  coordinateLaw N {b | affinePaths N s X Y b ∈ containerSurvives N L a Ω}

theorem containerSurvivalMass_reverse (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) (s : Duration) (X Y : Start N) :
    containerSurvivalMass N L a Ω s X Y = containerSurvivalMass N L a Ω s Y X := by
  have hs := (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2 N L a Ω hΩ).2
  have hB : MeasurableSet {b | affinePaths N s Y X b ∈ containerSurvives N L a Ω} :=
    hs.measurableSet.preimage (continuous_affinePaths N s Y X).measurable
  unfold containerSurvivalMass
  rw [← (reverseCoordinates_preserving N).measure_preimage hB.nullMeasurableSet]
  congr 1
  ext b
  change (∀ t, affinePaths N s X Y b t ∈ containerAllowed N L a Ω) ↔
    (∀ t, affinePaths N s Y X (reverseCoordinates N b) t ∈ containerAllowed N L a Ω)
  simp_rw [affinePaths_reverse]
  constructor
  · intro h t
    exact h _
  · intro h t
    simpa only [OAI.HardSphere.Wiener.reverseTime_reverse] using
      h (OAI.HardSphere.Wiener.reverseTime t)

theorem containerSurvivalMass_permute (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) (s : Duration) (π : Equiv.Perm (Fin N)) (X Y : Start N) :
    containerSurvivalMass N L a Ω s (fun i => X (π i)) (fun i => Y (π i)) =
      containerSurvivalMass N L a Ω s X Y := by
  have hs := (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2 N L a Ω hΩ).2
  have hB : MeasurableSet {b | affinePaths N s (fun i => X (π i))
      (fun i => Y (π i)) b ∈ containerSurvives N L a Ω} :=
    hs.measurableSet.preimage
      (continuous_affinePaths N s (fun i => X (π i)) (fun i => Y (π i))).measurable
  unfold containerSurvivalMass
  rw [← (permuteCoordinates_preserving N π).measure_preimage hB.nullMeasurableSet]
  congr 1
  ext b
  change (∀ t, (fun i => affinePaths N s X Y b t (π i)) ∈ containerAllowed N L a Ω) ↔
    (∀ t, affinePaths N s X Y b t ∈ containerAllowed N L a Ω)
  simp_rw [containerAllowed_permute]

theorem euclideanBridge_survives (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) (s : Duration) (X Y : Start N) :
    euclideanBridge N s X Y (containerSurvives N L a Ω) =
      endpointWeight N s X Y * containerSurvivalMass N L a Ω s X Y := by
  have hs := (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2 N L a Ω hΩ).2
  rw [euclideanBridge, Measure.smul_apply, smul_eq_mul, normalized_bridge_coordinates,
    Measure.map_apply (continuous_affinePaths N s X Y).measurable hs.measurableSet]
  rfl

theorem euclideanBridge_survives_reverse (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) (s : Duration) (X Y : Start N) :
    euclideanBridge N s X Y (containerSurvives N L a Ω) =
      euclideanBridge N s Y X (containerSurvives N L a Ω) := by
  rw [euclideanBridge_survives N L a Ω hΩ, euclideanBridge_survives N L a Ω hΩ,
    containerSurvivalMass_reverse N L a Ω hΩ]
  congr 1
  unfold endpointWeight
  apply Finset.prod_congr rfl
  intro i _
  simp only [heatDensity, norm_sub_rev]

theorem euclideanBridge_survives_permute (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) (s : Duration) (X Y : Start N) (π : Equiv.Perm (Fin N)) :
    euclideanBridge N s (fun i => X (π i)) (fun i => Y (π i)) (containerSurvives N L a Ω) =
      euclideanBridge N s X Y (containerSurvives N L a Ω) := by
  rw [euclideanBridge_survives N L a Ω hΩ, euclideanBridge_survives N L a Ω hΩ,
    endpointWeight_permute, containerSurvivalMass_permute N L a Ω hΩ]

theorem KernelSymmetryStatement_holds : SFLean.Full.Slabs.KernelSymmetryStatement := by
  constructor
  · intro N L a _ s Y Z π
    apply kernelMass_symmetries
    · intro X Y
      exact torusBridge_survives_reverse N L a s (representative N L X) (representative N L Y)
    · intro X Y σ
      exact torusBridge_survives_permute N L a s σ (representative N L X) (representative N L Y)
  · intro N L a Ω x₀ h s Y Z π
    apply kernelMass_symmetries
    · intro X Y
      exact euclideanBridge_survives_reverse N L a Ω h.2.2.1 s X Y
    · intro X Y σ
      exact euclideanBridge_survives_permute N L a Ω h.2.2.1 s X Y σ

end SFLean.Full.W.SLW039
