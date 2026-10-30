module

public import SFLean.W.RESID12.Readout
public import SFLean.W.RESID12.PhysicalPair

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID12
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.AFD27 SFLean.Full.W.THW071

theorem SectorKineticReadoutStatement_of_slicedColorForm
    (h : SFLean.Full.Contrib.RESID12.SlicedColorFormStatement) :
    SFLean.Full.Contrib.AFD27.SectorKineticReadoutStatement :=
  SectorKineticReadoutStatement_of_residuals h ColorMarginalCovarianceStatement_holds

theorem vacuum_sector_readout {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) (σ : State g 0) (l : LocalizationData g 0) (j : Fin 1) :
    l.weight j * (stateKinetic (l.inside j) + stateKinetic (l.outside j)) =
      (Nat.choose 0 j.val : ℝ) * ∑' n, σ.weight n *
        kinetic (colorJet hm (firstLabels 0 j.val) (σ.vector n)) := by
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  simp [stateKinetic, kinetic]

end SFLean.Full.W.RESID12
