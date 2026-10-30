module

public import SFLean.Full.Thermal.Slab.MarkovNodes

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SFLean.Full.Contrib.AMM10
open SFLean.Full.Defs.Paths (R3)
open SFLean.Full.Thermal.Slab

def exitWeight (s u : ℝ) (k : ℕ) (z : SinglePath) : ℝ≥0∞ :=
  {w : SinglePath | exitTime w k ≤ 1/2}.indicator
    (fun w => ENNReal.ofReal (Real.exp (-s*u*exitTime w k))) z

def exitLaplaceIntegral (s u : ℝ) (k : ℕ) (y : R3) : ℝ≥0∞ :=
  ∫⁻ z, exitWeight s u k z ∂motion u y

/-- Iterate a uniform one-exit transform bound using the rescaled future law. -/
def ExitLaplaceIterationStatement : Prop :=
  FreeLawProbabilityStatement → StrongMarkovExitStatement →
  ∀ s b : ℝ, 0 < s → 0 ≤ b →
    (∀ u y, 0 < u → u ≤ 1 → exitLaplaceIntegral s u 1 y ≤ ENNReal.ofReal b) →
    ∀ u k y, 0 < u → u ≤ 1 →
      exitLaplaceIntegral s u k y ≤ ENNReal.ofReal (b^k)

/-- Restart the completed-exit transform after the bounded first exit. -/
def ExitRestartIntegralStatement : Prop :=
  StrongMarkovExitStatement → ∀ s u k y, 0 < s → 0 < u → u ≤ 1 →
    exitLaplaceIntegral s u (k+1) y ≤
      ∫⁻ z, exitWeight s u 1 z *
        exitLaplaceIntegral s (u*(1-(firstExitStop z).val)) k (z (firstExitStop z))
        ∂motion u y

end SFLean.Full.Contrib.AMM10
