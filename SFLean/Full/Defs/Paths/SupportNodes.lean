module

public import SFLean.Full.Defs.Paths.BridgeNodes
public import Mathlib.Probability.Independence.Basic

@[expose] public section

/-! Second split of the small-ball argument: finite heads, small tails, and
independence of the disjoint Gaussian coordinate sets.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators
namespace SFLean.Full.Defs.Paths

def seriesHead (m : ℕ) (ω : Noise) : C(Time, ℝ) := ∑ n ∈ Finset.range m, level n ω
def seriesTail (m : ℕ) (ω : Noise) : C(Time, ℝ) := ∑' n : ℕ, level (n+m) ω
def SeriesTailControlStatement : Prop :=
  GaussianSeriesStatement → ∀ ε : ℝ, 0 < ε → ∃ m : ℕ,
    (1/2 : ℝ≥0∞) ≤ noiseLaw {ω | ‖seriesTail m ω‖ < ε}
def SeriesHeadSmallStatement : Prop :=
  ∀ (m : ℕ) (ε : ℝ), 0 < ε → 0 < noiseLaw {ω | ‖seriesHead m ω‖ < ε}
def SeriesHeadTailIndependentStatement : Prop :=
  ∀ m : ℕ, ProbabilityTheory.IndepFun (seriesHead m) (seriesTail m) noiseLaw
def SeriesSmallBallStatement : Prop :=
  GaussianSeriesStatement → SeriesTailControlStatement → SeriesHeadSmallStatement →
    SeriesHeadTailIndependentStatement → BridgeSmallBallStatement

theorem assemble_small_ball (hseries : GaussianSeriesStatement) (htail : SeriesTailControlStatement)
    (hhead : SeriesHeadSmallStatement) (hindep : SeriesHeadTailIndependentStatement)
    (hball : SeriesSmallBallStatement) : BridgeSmallBallStatement :=
  hball hseries htail hhead hindep

end SFLean.Full.Defs.Paths
