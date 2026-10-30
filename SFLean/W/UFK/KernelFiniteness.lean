module

public import SFLean.W.UFK.Base
public import SFLean.W.HFKA.PeriodicMass
public import SFLean.W.WSFK.Kernel

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK
open Defs.Paths Thermal.Sandwich Contrib.SUPT WSFK

theorem colorPathKernel_finite {N C : ℕ} {L : Length}
    (B : ColorGeometry (Torus L) N C)
    (hgeometry : Fix2.SAND.GeometricRealization B (torusCharts L))
    (σ : Assignment N C) (V : Configuration N L → ℝ) (hV : Measurable V)
    (M : ℝ) (hM : ∀ x, |V x| ≤ M) (t : Duration) (X Y : Configuration N L) :
    colorPathKernel L B σ V t X Y ≠ ⊤ := by
  rw [← periodicMass_eq_colorPathKernel B hgeometry σ V hV M hM]
  exact HFKA.PeriodicMassFinitenessStatement_holds (Direction N) L (flatRates σ)
    (flatRates_pos σ) (flatAllowed B σ)
    ((colorAllowed_open B hgeometry σ).preimage (flatten N L).symm.continuous)
    (flatPotential B σ V) (flatPotential_measurable B σ V hV)
    (|sectorGap B σ| + max 0 M) (by positivity) (flatPotential_bound B σ V M hM) t _ _

end SFLean.Full.W.UFK
