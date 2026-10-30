module

public import SFLean.W.DEDUP15.CoordinateExpansion
public import SFLean.W.DEDUP15.GramSeparation
public import SFLean.W.AFD25.ColorSpectral
public import SFLean.Full.Contrib.ACAL.Profiles

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.DEDUP15
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem ColorSpectralizationStatement_holds :
    SFLean.Full.Contrib.ACAL.ColorSpectralizationStatement := by
  intro p _ J O m σ _ hm hσ _
  have hinside (j : Fin (J+1)) : ∃ ρ : State p.geometry j.val,
      0 < THW072.sectorWeight σ m j → spectralStateValid ρ ∧
      ∀ᵐ X ∂configLaw p.geometry j.val,
      ∀ᵐ Y ∂configLaw p.geometry j.val,
        Integrable (fun Z => sectorKernel σ m j.val
          (joinConfig (Nat.le_of_lt_succ j.isLt) X Z)
          (joinConfig (Nat.le_of_lt_succ j.isLt) Y Z))
            (configLaw p.geometry (J-j.val)) ∧
        stateKernel ρ X Y = (∫ Z, sectorKernel σ m j.val
          (joinConfig (Nat.le_of_lt_succ j.isLt) X Z)
          (joinConfig (Nat.le_of_lt_succ j.isLt) Y Z)
            ∂configLaw p.geometry (J-j.val)) /
              (THW072.sectorWeight σ m j : ℂ) := by
    by_cases hw : 0 < THW072.sectorWeight σ m j
    · obtain ⟨ρ, hρ, hk⟩ := AFD25.coordinateSectorState CoordinateGramExpansionStatement_holds
        GramKernelSeparationStatement_holds THW010.DensitySpectralizationStatement_holds σ hσ hm j hw
        (fun Z => joinConfig (Nat.le_of_lt_succ j.isLt) Z.1 Z.2)
        (THW008.joinConfig_measurePreserving _ (Nat.le_of_lt_succ j.isLt))
      exact ⟨ρ, fun _ => ⟨hρ, hk⟩⟩
    · exact ⟨⟨0, 0⟩, fun h => (hw h).elim⟩
  have houtside (j : Fin (J+1)) : ∃ ρ : State p.geometry (J-j.val),
      0 < THW072.sectorWeight σ m j → spectralStateValid ρ ∧
      ∀ᵐ X ∂configLaw p.geometry (J-j.val),
      ∀ᵐ Y ∂configLaw p.geometry (J-j.val),
        Integrable (fun Z => sectorKernel σ m j.val
          (joinConfig (Nat.le_of_lt_succ j.isLt) Z X)
          (joinConfig (Nat.le_of_lt_succ j.isLt) Z Y))
            (configLaw p.geometry j.val) ∧
        stateKernel ρ X Y = (∫ Z, sectorKernel σ m j.val
          (joinConfig (Nat.le_of_lt_succ j.isLt) Z X)
          (joinConfig (Nat.le_of_lt_succ j.isLt) Z Y)
            ∂configLaw p.geometry j.val) /
              (THW072.sectorWeight σ m j : ℂ) := by
    by_cases hw : 0 < THW072.sectorWeight σ m j
    · have : SigmaFinite (configLaw p.geometry j.val) :=
        THW008.configLaw_sigmaFinite _ _
      have : SigmaFinite (configLaw p.geometry (J-j.val)) :=
        THW008.configLaw_sigmaFinite _ _
      obtain ⟨ρ, hρ, hk⟩ := AFD25.coordinateSectorState CoordinateGramExpansionStatement_holds
        GramKernelSeparationStatement_holds THW010.DensitySpectralizationStatement_holds σ hσ hm j hw
        (fun Z => joinConfig (Nat.le_of_lt_succ j.isLt) Z.2 Z.1)
        ((THW008.joinConfig_measurePreserving _ (Nat.le_of_lt_succ j.isLt)).comp
          Measure.measurePreserving_swap)
      exact ⟨ρ, fun _ => ⟨hρ, hk⟩⟩
    · exact ⟨⟨0, 0⟩, fun h => (hw h).elim⟩
  choose ρ hρ using hinside
  choose τ hτ using houtside
  let l : LocalizationData p.geometry J :=
    ⟨THW072.sectorWeight σ m, ρ, τ⟩
  refine ⟨l, ⟨fun _ => rfl, ?_⟩, THW072.sectorWeight_nonneg σ m,
    AFD25.sectorWeight_sum σ hσ hm, ?_⟩
  · intro j hj
    exact ⟨(hρ j hj).2, (hτ j hj).2⟩
  · intro j hj
    exact ⟨(hρ j hj).1, (hτ j hj).1⟩

end SFLean.Full.W.DEDUP15
