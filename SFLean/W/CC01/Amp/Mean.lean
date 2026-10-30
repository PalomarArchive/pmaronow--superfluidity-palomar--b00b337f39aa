module

public import SFLean.W.CC01.Amp.Abstract
public import SFLean.W.CC01.Amp.Permutation

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

namespace SFLean.Full.W.CC01.Amp
open SFLean.Full.NCRI
open SFLean.Full.Slabs hiding slabLaw clampTime

def slabMean (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ) (δ : Duration)
    (c : (Fin N → R3) × (Fin N → R3)) : ℝ :=
  ∫ d, slabArea d.2 ∂SFLean.Full.Slabs.slabLaw (containerGas N L a Ω 0) δ c

theorem normalized_area_congr (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (δ : Duration) (c c' : (Fin N → R3) × (Fin N → R3))
    (hd : (rawSlab (containerGas N L a Ω 0) δ c).map (fun d => slabArea d.2) =
      (rawSlab (containerGas N L a Ω 0) δ c').map (fun d => slabArea d.2)) :
    (SFLean.Full.Slabs.slabLaw (containerGas N L a Ω 0) δ c).map (fun d => slabArea d.2) =
      (SFLean.Full.Slabs.slabLaw (containerGas N L a Ω 0) δ c').map (fun d => slabArea d.2) := by
  have hA : Measurable (fun d : Slab N R3 => slabArea d.2) :=
    (SFLean.Full.W.LNX051.measurable_slabArea N).comp measurable_snd
  have hm : kernelMass (containerGas N L a Ω 0) δ c =
      kernelMass (containerGas N L a Ω 0) δ c' := by
    have h := congrArg (fun μ : Measure ℝ => μ univ) hd
    unfold kernelMass
    simpa only [Measure.map_apply hA MeasurableSet.univ, preimage_univ] using h
  simp only [SFLean.Full.Slabs.slabLaw, hm]
  split_ifs
  · rfl
  · rw [Measure.map_smul _ hA.aemeasurable, Measure.map_smul _ hA.aemeasurable, hd]

theorem slabMean_congr (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (δ : Duration) (c c' : (Fin N → R3) × (Fin N → R3))
    (hd : (rawSlab (containerGas N L a Ω 0) δ c).map (fun d => slabArea d.2) =
      (rawSlab (containerGas N L a Ω 0) δ c').map (fun d => slabArea d.2)) :
    slabMean Ω N L a δ c = slabMean Ω N L a δ c' := by
  have hA : Measurable (fun d : Slab N R3 => slabArea d.2) :=
    (SFLean.Full.W.LNX051.measurable_slabArea N).comp measurable_snd
  have h := congrArg (fun μ : Measure ℝ => ∫ t, t ∂μ)
    (normalized_area_congr N L a Ω δ c c' hd)
  rw [integral_map (f := fun t : ℝ => t) hA.aemeasurable
    measurable_id.aestronglyMeasurable,
    integral_map (f := fun t : ℝ => t) hA.aemeasurable
    measurable_id.aestronglyMeasurable] at h
  exact h

theorem slabMean_permute (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) (δ : Duration) (Y Z : Fin N → R3) (π σ : Equiv.Perm (Fin N)) :
    slabMean Ω N L a δ (fun i => Y (π i),fun i => Z (σ i)) =
      slabMean Ω N L a δ (Y,Z) := by
  apply slabMean_congr
  exact (raw_area_permute_left N L a Ω hΩ δ Y (fun i => Z (σ i)) π).trans
    (raw_area_permute_right N L a Ω δ Y Z σ)

def cutPredictor (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ) (δ : Duration)
    (x : ConfigurationPath N) : ℝ := slabMean Ω N L a δ (x 0,x 1)

/-- This predictor is constant on the exact unordered-cut equivalence relation. -/
theorem cutPredictor_sameCuts (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) (δ : Duration) (x y : ConfigurationPath N) (h : sameCuts x y) :
    cutPredictor Ω N L a δ x = cutPredictor Ω N L a δ y := by
  obtain ⟨⟨π, hπ⟩, ⟨σ, hσ⟩⟩ := h
  unfold cutPredictor
  rw [funext hπ, funext hσ]
  exact slabMean_permute N L a Ω hΩ δ (y 0) (y 1) π σ

theorem cutMean_physicalData (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ)
    (T : Temperature) (δ : Duration) (hs : ContainerStanding N L a Ω)
    (c : (Fin N → R3) × (Fin N → R3)) :
    cutMean (physicalData Ω N L a T δ hs) c = slabMean Ω N L a δ c := by
  change (∫ d, scalarPiece (containerGas N L a Ω 0) e3 d ∂_) = _
  simp_rw [scalarPiece_eq_slabArea]
  rfl

theorem measurable_slabMean (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ)
    (hs : ContainerStanding N L a Ω) (δ : Duration) :
    Measurable (slabMean Ω N L a δ) := by
  have hm := kernelMeasurable Ω N L a hs
  let κ := conditionalKernel (containerGas N L a Ω 0) hm δ
  have : ProbabilityTheory.IsMarkovKernel κ := ⟨slabLaw_probability _ δ⟩
  have hf : Measurable (fun z : ((Fin N → R3) × (Fin N → R3)) × Slab N R3 =>
      slabArea z.2.2) := (SFLean.Full.W.LNX051.measurable_slabArea N).comp
        (measurable_snd.comp measurable_snd)
  have h : StronglyMeasurable (fun c => ∫ d : Slab N R3, slabArea d.2 ∂κ c) :=
    hf.stronglyMeasurable.integral_kernel_prod_right'
  exact h.measurable

theorem measurable_cutPredictor (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ)
    (hs : ContainerStanding N L a Ω) (δ : Duration) :
    Measurable (cutPredictor Ω N L a δ) :=
  (measurable_slabMean Ω N L a hs δ).comp
    ((ContinuousMap.measurable_eval 0).prodMk (ContinuousMap.measurable_eval 1))

/-- On the physical slab, its endpoint predictor agrees with its conditional mean. -/
theorem cutPredictor_ae_mean (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ)
    (T : Temperature) (δ : Duration) (hs : ContainerStanding N L a Ω)
    (hδ : δ.val < T.val⁻¹) :
    (fun z => cutPredictor Ω N L a δ z.2.2) =ᵐ[(physicalData Ω N L a T δ hs).μδ]
      (fun z => cutMean (physicalData Ω N L a T δ hs) z.1) := by
  let A := physicalData Ω N L a T δ hs
  have hi := physicalData_inputs Ω N L a T δ hs hδ
  have hn := (schedule (beta T) δ hδ.le).1
  let j : Fin (fullCount (beta T) δ) := ⟨0, by omega⟩
  obtain ⟨hc, _, _, hm, _⟩ := hi.2
  have hpair : Measurable (fun w => (A.cutPair j (A.C w), A.Dj j w)) :=
    ((hc j).comp hi.1.2.2.2.2.2.1).prodMk (hi.1.2.2.2.2.2.2.1 j)
  have hF : Measurable (fun z : ((Fin N → R3) × (Fin N → R3)) × Slab N R3 =>
      cutPredictor Ω N L a δ z.2.2) :=
    (measurable_cutPredictor Ω N L a hs δ).comp (measurable_snd.comp measurable_snd)
  have hM : Measurable (fun z : ((Fin N → R3) × (Fin N → R3)) × Slab N R3 =>
      cutMean A z.1) := (measurable_cutMean A hi).comp measurable_fst
  rw [← hm j]
  apply (ae_map_iff hpair.aemeasurable (measurableSet_eq_fun hF hM)).2
  filter_upwards [SFLean.Full.W.SLW010.EndpointSupportStatement_holds.2
    N L a Ω 0 hs (beta T) δ hδ.le] with w hw
  have he := hw (fullIndex (beta T) δ j)
  change slabMean Ω N L a δ ((fullPiece (beta T) δ j w).2 0,
    (fullPiece (beta T) δ j w).2 1) = cutMean A (fullCuts (beta T) δ j w.1)
  rw [cutMean_physicalData]
  change slabMean Ω N L a δ
    ((w.2 (fullIndex (beta T) δ j)).2 SFLean.Full.Defs.Paths.zeroTime,
      (w.2 (fullIndex (beta T) δ j)).2 SFLean.Full.Defs.Paths.oneTime) =
      slabMean Ω N L a δ (w.1 (fullIndex (beta T) δ j),
        w.1 (nextIndex (fullIndex (beta T) δ j)))
  rw [he.1, he.2]
  exact slabMean_permute N L a Ω hs.2.2.1 δ _ _ 1 (codeEquiv (fullPiece (beta T) δ j w).1)

end SFLean.Full.W.CC01.Amp
