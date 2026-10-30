module

public import SFLean.W.CC01.Amp.Mean

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

namespace SFLean.Full.W.CC01.Amp
open SFLean.Full.NCRI
open SFLean.Full.Slabs hiding slabLaw clampTime

/-- The unordered-cut predictor realizes the conditional energy used in amplification. -/
theorem cutPredictor_energy (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ)
    (T : Temperature) (δ : Duration) (hs : ContainerStanding N L a Ω)
    (hδ : δ.val < T.val⁻¹) :
    MemLp (cutPredictor Ω N L a δ) 2 (SFLean.Full.NCRI.slabLaw Ω N L a T δ) ∧
      (∫ x, (slabArea x - cutPredictor Ω N L a δ x)^2
        ∂SFLean.Full.NCRI.slabLaw Ω N L a T δ) =
        slabEnergy (physicalData Ω N L a T δ hs) := by
  let A := physicalData Ω N L a T δ hs
  have hi := physicalData_inputs Ω N L a T δ hs hδ
  have hn := (schedule (beta T) δ hδ.le).1
  have hmean := cutPredictor_ae_mean Ω N L a T δ hs hδ
  have hm := measurable_cutPredictor Ω N L a hs δ
  have hp : Measurable (fun z : ((Fin N → R3) × (Fin N → R3)) × Slab N R3 => z.2.2) :=
    measurable_snd.comp measurable_snd
  have hμ : A.μδ.map (fun z => z.2.2) = SFLean.Full.NCRI.slabLaw Ω N L a T δ :=
    native_slab_marginal Ω N L a T δ hs hδ
  have hφ : ∀ z, A.φ z = slabArea z.2.2 := fun z => scalarPiece_eq_slabArea N L a Ω z.2
  have hf : MemLp (cutPredictor Ω N L a δ) 2 (SFLean.Full.NCRI.slabLaw Ω N L a T δ) := by
    rw [← hμ]
    exact (memLp_map_measure_iff hm.aestronglyMeasurable hp.aemeasurable).2
      ((cutMean_memLp hn A hi).ae_eq hmean.symm)
  refine ⟨hf, ?_⟩
  have hres : Measurable (fun x => (slabArea x - cutPredictor Ω N L a δ x)^2) :=
    ((SFLean.Full.W.LNX051.measurable_slabArea N).sub hm).pow_const 2
  rw [← hμ, integral_map hp.aemeasurable hres.aestronglyMeasurable]
  unfold slabEnergy
  apply integral_congr_ae
  filter_upwards [hmean] with z hz
  rw [hz, hφ]

end SFLean.Full.W.CC01.Amp

namespace SFLean.Full.W.CC01
open SFLean.Full.NCRI

theorem SlabAmplificationStatement_holds :
    SFLean.Full.Contrib.CC01.NCRI.SlabAmplificationStatement := by
  intro Ω N L a T δ hΩ hN ha hcfg hδ v _hv hbound
  let hs := Amp.standing Ω N L a hΩ hN ha hcfg
  let A := Amp.physicalData Ω N L a T δ hs
  have hi := Amp.physicalData_inputs Ω N L a T δ hs hδ
  have hn := (SFLean.Full.Slabs.schedule (beta T) δ hδ.le).1
  obtain ⟨hf, he⟩ := Amp.cutPredictor_energy Ω N L a T δ hs hδ
  have hv := hbound (Amp.cutPredictor Ω N L a δ) hf
    (Amp.cutPredictor_sameCuts N L a Ω hΩ.1 δ)
  rw [he] at hv
  have hamb := (Amp.amplify_energy hn A hi).2
  exact (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)).trans hamb

/-- The original NCRI HCR consumer now has no amplification premise. -/
theorem ContainerSlabHCRStatement_holds : ContainerSlabHCRStatement :=
  SFLean.Full.Contrib.CC01.NCRI.slab_hcr_from_amplification SlabAmplificationStatement_holds

end SFLean.Full.W.CC01
