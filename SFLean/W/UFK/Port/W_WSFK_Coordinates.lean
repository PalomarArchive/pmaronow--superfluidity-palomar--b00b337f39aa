module

public import SFLean.W.WSFK.Coordinates
public import SFLean.W.UFK.Base

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.WSFK


set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.SUPT

theorem P_W_WSFK_periodic_instance (h : SFLean.Full.Contrib.UFK.BasisStatement)
    {N C : ℕ} {L : Length} (B : ColorGeometry (Torus L) N C)
    (hgeometry : Fix2.SAND.GeometricRealization B (torusCharts L))
    (σ : Assignment N C) (V : Defs.Paths.Configuration N L → ℝ)
    (hV : Measurable V) (M : ℝ) (hM : ∀ x, |V x| ≤ M) :
    (∀ t x y, Contrib.BHYP.periodicMass (Direction N) L (flatRates σ)
      (flatAllowed B σ) (flatPotential B σ V) t x y ≠ ⊤) ∧
    Contrib.BHYP.KernelEnergyStatement (Contrib.BHYP.periodicLaw (Direction N) L)
      (Contrib.BHYP.periodicFormDomain (Direction N) L (flatAllowed B σ))
      (Contrib.BHYP.scalarForm (Contrib.BHYP.periodicLaw (Direction N) L)
        (flatRates σ) (flatPotential B σ V))
      (Contrib.BHYP.periodicKernel (Direction N) L (flatRates σ)
        (flatAllowed B σ) (flatPotential B σ V))
      (|sectorGap B σ| + max 0 M) := by
  exact h.2 N L (flatRates σ) (rates13_flat σ)
    (flatAllowed B σ) ((colorAllowed_open B hgeometry σ).preimage
      (flatten N L).symm.continuous)
    (flatPotential B σ V) (flatPotential_measurable B σ V hV)
    (|sectorGap B σ| + max 0 M) (add_nonneg (abs_nonneg _) (le_max_left _ _))
    (flatPotential_bound B σ V M hM)

end SFLean.Full.W.UFK
