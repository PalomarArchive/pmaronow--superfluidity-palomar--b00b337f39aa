module

public import SFLean.Full.Contrib.AFC.Tests

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.AFC
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab

def driftSmall (s : Spatial) (q : Parameters) (L : ℝ) : Prop :=
  2 ≤ density q^(1/12 : ℝ) ∧
  4*(L+density q^(1/12 : ℝ))/((meshCount q : ℝ)*radius q) ≤ 1 ∧
  4*(L+density q^(1/12 : ℝ))*((density q)⁻¹/delta q) ≤ closeScale s q/16

def DriftThresholdStatement : Prop :=
  ∀ s : Spatial, spatialRanges s → ∀ t L : ℝ, 0 < t → 0 ≤ L →
    ∃ D0 : ℝ, 2 < D0 ∧ ∀ q : Parameters,
      q.t = t → alphaWindow s q → D0 ≤ density q → scaleRanges s q →
      driftSmall s q L

def PinRegularStatement : Prop :=
  ∀ (s : Spatial) (q : Parameters) (L : ℝ), spatialRanges s →
    2 < density q → 0 < radius q → 0 < q.t → 0 ≤ L →
    scaleRanges s q → driftSmall s q L → ∀ (y z : R3) (w : SinglePath),
      ‖z-y‖ ≤ L → marginRegular s q w → pathDiameter w ≤ density q^(1/12 : ℝ) →
      regular s q (pin y z w)

def TwoPinRegularStatement : Prop :=
  ∀ (s : Spatial) (q : Parameters) (L : ℝ), spatialRanges s →
    2 < density q → 0 < radius q → 0 < q.t → 0 ≤ L →
    scaleRanges s q → driftSmall s q L → ∀ (y u z v : R3) (w : SinglePath),
      ‖y-v‖ ≤ L → ‖u-v‖ ≤ L → ‖z-v‖ ≤ L →
      marginRegular s q w → pathDiameter w ≤ density q^(1/12 : ℝ) →
      regular s q (twoPin y u z w)

/-- Each interpolating line stays in the prescribed ball. -/
def TwoPinEscapeStatement : Prop :=
  ∀ (y u z v : R3) (w : SinglePath),
    ‖y-v‖ ≤ 3 → ‖u-v‖ ≤ 3 → ‖z-v‖ ≤ 3 →
    (∃ a : Time, 10 < ‖twoPin y u z w a-v‖) → 3 < pathDiameter w

end SFLean.Full.Contrib.AFC
