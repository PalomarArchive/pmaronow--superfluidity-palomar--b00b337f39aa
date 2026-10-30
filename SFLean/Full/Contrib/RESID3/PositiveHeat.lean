module

public import SFLean.Full.Contrib.RESID220.KernelPairing

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.Contrib.RESID3
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.RESID220

/-- The positive scalar heat representation for either native geometry. -/
def PositiveHeatKernelStatement : Prop :=
  SUPT.ScalarFKStatement → ∀ g : Geometry, geometryValid g →
    ∀ r j W, 0 < r → 0 < j → boundedField W →
    ∀ (a : ℕ → ℝ) (v : ℕ → Jet g j),
      LabelledEigenfamily g r j W a v →
        ∃ K, PositiveHeatPairing g j a v K

end SFLean.Full.Contrib.RESID3
