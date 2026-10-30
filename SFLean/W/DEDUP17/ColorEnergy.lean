module

public import SFLean.W.DEDUP17.Localization
public import SFLean.W.DEDUP17.Position
public import SFLean.W.AFD27.Kinetic

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.DEDUP17
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem color_kinetic_balance_of_readout
    (h : SFLean.Full.Contrib.DEDUP17.SectorKineticReadoutStatement)
    {p : Parameters} (hp : parametersValid p) {J : ℕ} {O : Set Point} {m : Masks}
    (σ : State p.geometry J) (l : LocalizationData p.geometry J)
    (hm : masksValid p.geometry O m) (hσ : stateValid (radius p) univ σ)
    (hk : finiteKinetic σ) (hl : localizationRelation σ m l)
    (hv : localizationValid p O l) :
    stateKinetic σ + expect σ (particleSum (maskCost m)) =
      ∑ j, l.weight j * (stateKinetic (l.inside j) + stateKinetic (l.outside j)) := by
  rw [AFD27.mixed_numberSector_ims hm hσ hk]
  exact Finset.sum_congr rfl fun j _ => (h p hp J O m σ l hm hσ hk hl hv j).symm

theorem ColorEnergyStatement_of_residuals
    (hkin : SFLean.Full.Contrib.DEDUP17.SectorKineticReadoutStatement)
    (hpos : SFLean.Full.Contrib.DEDUP17.ColorPositionMarginalsStatement) :
    SFLean.Full.Contrib.ACAL.ColorEnergyStatement := by
  intro p hp
  apply (THW061.colorEnergy_iff_balances p).mpr
  intro J O m σ l hm hσ hk hl hv
  exact ⟨color_kinetic_balance_of_readout hkin hp σ l hm hσ hk hl hv,
    fun _W hW => color_field_balance_of_position hpos hp σ l hm hσ hl hv hW⟩

theorem ColorEnergyStatement_of_readout_and_kernel_position
    (hkin : SFLean.Full.Contrib.DEDUP17.SectorKineticReadoutStatement)
    (hpos : SFLean.Full.Contrib.AFD28.KernelPositionMarginalStatement) :
    SFLean.Full.Contrib.ACAL.ColorEnergyStatement :=
  ColorEnergyStatement_of_residuals hkin
    (ColorPositionMarginalsStatement_of_kernel_position hpos)

theorem SectorKineticReadoutStatement_to_afd
    (h : SFLean.Full.Contrib.DEDUP17.SectorKineticReadoutStatement) :
    SFLean.Full.Contrib.AFD27.SectorKineticReadoutStatement := by
  intro q hp
  exact h (SFLean.Full.Contrib.AFD.energy q) hp

theorem vacuum_color_energy (p : Parameters) (O : Set Point) (m : Masks)
    (σ : State p.geometry 0) (l : LocalizationData p.geometry 0) (W : Point → ℝ)
    (hm : masksValid p.geometry O m) (hσ : stateValid (radius p) univ σ) :
    Integrable (particleSum (maskCost m)) (positionLaw σ) ∧
    functional p W σ + expect σ (particleSum (maskCost m)) + p.T * entropy σ =
      ∑ j, l.weight j * (functional p W (l.inside j) + functional p W (l.outside j) +
        p.T * (entropy (l.inside j) + entropy (l.outside j))) := by
  refine ⟨THW061.particleSum_maskCost_integrable σ (radius p) O m hσ hm, ?_⟩
  apply (THW061.color_energy_balance_iff p σ m l W).mpr
  simp [stateKinetic, kinetic, Direction, expect, particleSum]

end SFLean.Full.W.DEDUP17
