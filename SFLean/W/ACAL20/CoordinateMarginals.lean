module

public import SFLean.Full.Contrib.ACAL.Energy
public import SFLean.Full.Contrib.ACAL20.KernelIdentification
public import SFLean.W.ACAL20.EnergyTransport
public import SFLean.W.ACAL20.KernelIntegrability
public import SFLean.W.THW025.RetainedMarginal

@[expose] public section

noncomputable section

open Classical Set MeasureTheory
open scoped Topology BigOperators ENNReal

namespace SFLean.Full.W.ACAL20

open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.ACAL20

theorem coordinateMarginal_of_slicePair
    (h : SliceKernelIdentificationStatement)
    {g : Geometry} {i k : ℕ} (hi : i ≤ i+k)
    {σ : State g (i+k)} {ρ : State g i}
    (hσ : spectralStateValid σ) (hρ : spectralStateValid ρ)
    (hp : ∀ u v : Scalar g i, statePair ρ u v =
      ∫ z, inner ℂ u (THX006.sliceEnsemble g i k σ z).1 *
        inner ℂ (THX006.sliceEnsemble g i k σ z).1 v
        ∂Measure.count.prod (configLaw g k)) : coordinateMarginal hi σ ρ := by
  have hk := h g i k σ hσ ρ hρ hp
  have hint := retained_kernel_integrable hi hσ
  unfold coordinateMarginal
  filter_upwards [hint, hk] with X hX hK
  filter_upwards [hX, hK] with Y hiY heY
  exact ⟨hiY, heY⟩

theorem CoordinateMarginalsStatement_of_kernelIdentification
    (h : SliceKernelIdentificationStatement) :
    SFLean.Full.Contrib.ACAL.CoordinateMarginalsStatement := by
  intro p hg j i hi σ hσ hkin
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨ρ, hρ, hf, henergy, hp⟩ := retained_energy_state hg
    hσ hkin
  refine ⟨ρ, hρ, hf, ?_, ?_⟩
  · simpa only [Nat.cast_add] using henergy
  · exact coordinateMarginal_of_slicePair h hi
      (THW025.stateValid_spectralStateValid hσ)
      (THW025.stateValid_spectralStateValid hρ) hp

end SFLean.Full.W.ACAL20
