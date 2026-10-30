module

public import SFLean.Full.Contrib.AFD27.Readout
public import SFLean.W.AFD27.SectorSum

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD27
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem ColorKineticStatement_of_readout
    (hread : SFLean.Full.Contrib.AFD27.SectorKineticReadoutStatement) :
    SFLean.Full.Contrib.AFD.ColorKineticStatement := by
  intro q hp J O m σ l hm hσ hk hl hv
  rw [mixed_numberSector_ims hm hσ hk]
  apply Finset.sum_congr rfl
  intro j _
  exact (hread q hp J O m σ l hm hσ hk hl hv j).symm

theorem vacuum_color_kinetic {g : Geometry} (σ : State g 0)
    (m : Masks) (l : LocalizationData g 0) :
    stateKinetic σ + expect σ (particleSum (maskCost m)) =
      ∑ j, l.weight j * (stateKinetic (l.inside j) + stateKinetic (l.outside j)) := by
  simp [stateKinetic, kinetic, Direction, expect, particleSum]

end SFLean.Full.W.AFD27
