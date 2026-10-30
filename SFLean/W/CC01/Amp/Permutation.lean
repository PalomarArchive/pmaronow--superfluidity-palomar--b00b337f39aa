module

public import SFLean.W.CC01.Amp.Native
public import SFLean.W.SLW039.KernelSymmetry

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

namespace SFLean.Full.W.CC01.Amp
open SFLean.Full.NCRI
open SFLean.Full.Slabs hiding slabLaw clampTime
open SFLean.Full.W.PATH011

def permutePath {N : ℕ} (π : Equiv.Perm (Fin N)) (x : ConfigurationPath N) :
    ConfigurationPath N := ⟨fun t i => x t (π i), by fun_prop⟩

theorem slabArea_permute {N : ℕ} (π : Equiv.Perm (Fin N)) (x : ConfigurationPath N) :
    slabArea (permutePath π x) = slabArea x := by
  exact Equiv.sum_comp π (fun i => bridgeArea 0 (particle x i))

theorem survives_permute {N : ℕ} (π : Equiv.Perm (Fin N)) (L : Length) (a : ℝ)
    (Ω : Set R3) (x : ConfigurationPath N) :
    permutePath π x ∈ SFLean.Full.Defs.Paths.containerSurvives N L a Ω ↔
      x ∈ SFLean.Full.Defs.Paths.containerSurvives N L a Ω := by
  exact forall_congr' (fun t => SFLean.Full.W.SLW039.containerAllowed_permute N L a Ω π (x t))

/-- Simultaneous relabeling of the two endpoints preserves the area distribution. -/
theorem bridge_area_permute (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) (δ : Duration) (Y Z : Fin N → R3) (π : Equiv.Perm (Fin N)) :
    ((SFLean.Full.Defs.Paths.euclideanBridge N δ (fun i => Y (π i))
      (fun i => Z (π i))).restrict (SFLean.Full.Defs.Paths.containerSurvives N L a Ω)).map slabArea =
    ((SFLean.Full.Defs.Paths.euclideanBridge N δ Y Z).restrict
      (SFLean.Full.Defs.Paths.containerSurvives N L a Ω)).map slabArea := by
  have hA := SFLean.Full.W.LNX051.measurable_slabArea N
  have hS := (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2 N L a Ω hΩ).2.measurableSet
  ext E hE
  rw [Measure.map_apply hA hE, Measure.map_apply hA hE,
    Measure.restrict_apply (hA hE), Measure.restrict_apply (hA hE)]
  simp only [SFLean.Full.Defs.Paths.euclideanBridge, Measure.smul_apply, smul_eq_mul,
    normalized_bridge_coordinates]
  rw [Measure.map_apply (continuous_affinePaths N δ _ _).measurable ((hA hE).inter hS),
    Measure.map_apply (continuous_affinePaths N δ _ _).measurable ((hA hE).inter hS),
    endpointWeight_permute]
  congr 1
  have hB := ((hA hE).inter hS).preimage
    (continuous_affinePaths N δ (fun i => Y (π i)) (fun i => Z (π i))).measurable
  rw [← (permuteCoordinates_preserving N π).measure_preimage hB.nullMeasurableSet]
  congr 1
  ext b
  change (slabArea (permutePath π (affinePaths N δ Y Z b)) ∈ E ∧
    permutePath π (affinePaths N δ Y Z b) ∈ _) ↔ _
  rw [slabArea_permute, survives_permute]
  rfl

theorem raw_area_distribution (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (δ : Duration) (Y Z : Fin N → R3) :
    (rawSlab (containerGas N L a Ω 0) δ (Y,Z)).map (fun d => slabArea d.2) =
      (N.factorial : ℝ≥0∞)⁻¹ • Measure.sum (fun π : Equiv.Perm (Fin N) =>
        ((SFLean.Full.Defs.Paths.euclideanBridge N δ Y (fun i => Z (π i))).restrict
          (SFLean.Full.Defs.Paths.containerSurvives N L a Ω)).map slabArea) := by
  have hA := SFLean.Full.W.LNX051.measurable_slabArea N
  have hAd : Measurable (fun d : Slab N R3 => slabArea d.2) := hA.comp measurable_snd
  rw [rawSlab, Measure.map_smul _ hAd.aemeasurable, Measure.map_sum hAd.aemeasurable]
  apply congrArg (fun μ : Measure ℝ => (N.factorial : ℝ≥0∞)⁻¹ • μ)
  apply congrArg Measure.sum
  funext π
  have htag : Measurable (fun x : ConfigurationPath N =>
      ((⟨π, π.bijective⟩ : SFLean.Full.Defs.Paths.PermCode N), x)) :=
    measurable_const.prodMk measurable_id
  exact Measure.map_map hAd htag

theorem raw_area_permute_right (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (δ : Duration) (Y Z : Fin N → R3) (π : Equiv.Perm (Fin N)) :
    (rawSlab (containerGas N L a Ω 0) δ (Y,fun i => Z (π i))).map (fun d => slabArea d.2) =
      (rawSlab (containerGas N L a Ω 0) δ (Y,Z)).map (fun d => slabArea d.2) := by
  rw [raw_area_distribution, raw_area_distribution]
  apply congrArg (fun μ : Measure ℝ => (N.factorial : ℝ≥0∞)⁻¹ • μ)
  exact Measure.sum_comp_equiv (Equiv.mulLeft π) (fun σ : Equiv.Perm (Fin N) =>
    ((SFLean.Full.Defs.Paths.euclideanBridge N δ Y (fun i => Z (σ i))).restrict
      (SFLean.Full.Defs.Paths.containerSurvives N L a Ω)).map slabArea)

theorem raw_area_permute_left (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) (δ : Duration) (Y Z : Fin N → R3) (π : Equiv.Perm (Fin N)) :
    (rawSlab (containerGas N L a Ω 0) δ (fun i => Y (π i),Z)).map (fun d => slabArea d.2) =
      (rawSlab (containerGas N L a Ω 0) δ (Y,Z)).map (fun d => slabArea d.2) := by
  rw [raw_area_distribution, raw_area_distribution]
  apply congrArg (fun μ : Measure ℝ => (N.factorial : ℝ≥0∞)⁻¹ • μ)
  trans Measure.sum (fun σ : Equiv.Perm (Fin N) =>
    ((SFLean.Full.Defs.Paths.euclideanBridge N δ Y (fun i => Z ((σ * π.symm) i))).restrict
      (SFLean.Full.Defs.Paths.containerSurvives N L a Ω)).map slabArea)
  · apply congrArg Measure.sum
    funext σ
    simpa using bridge_area_permute N L a Ω hΩ δ Y (fun i => Z (σ (π.symm i))) π
  · exact Measure.sum_comp_equiv (Equiv.mulRight π.symm) (fun σ : Equiv.Perm (Fin N) =>
      ((SFLean.Full.Defs.Paths.euclideanBridge N δ Y (fun i => Z (σ i))).restrict
        (SFLean.Full.Defs.Paths.containerSurvives N L a Ω)).map slabArea)

end SFLean.Full.W.CC01.Amp
