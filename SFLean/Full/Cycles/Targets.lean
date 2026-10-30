module

public import SFLean.Full.Cycles.Vocabulary

@[expose] public section

/-! Concrete Chapter 4 targets. Durations are physical; paths use [0,1]. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Cycles
open SFLean.Full.Defs.Paths

def CycleDeletionStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (β : Duration), Std N L a →
    partition N L a β ≠ 0 ∧ partition N L a β ≠ ⊤ ∧
    ∀ F : ∀ m : ℕ, Loop L → ℝ≥0∞, (∀ m, Measurable (F m)) →
      (∫⁻ s, cycleSum N L F s ∂bose N L a β) ≤
        ∑ m ∈ Finset.Icc 1 N,
          (partition (N - m) L a β / ((m : ℝ≥0∞) * partition N L a β)) *
            ∫⁻ γ, F m γ ∂(if hm : 0 < m then loopBridge L (multipleDuration m hm β) else 0)

def LoopSectorsStatement : Prop :=
  ∀ (L : Length) (t : Duration), Measurable (integerLoopWinding L) ∧
    ∀ k : Z3, loopBridge L t {γ | integerLoopWinding L γ = k} =
      ENNReal.ofReal (L.val ^ 3 * heatDensity t (L.val • integerVector k))

def CycleWindingStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (β : Duration), Std N L a →
    ∀ᵐ s ∂bose N L a β,
      (∀ c ∈ cycles N L s,
        loopWinding L c.2 = integerVector (integerLoopWinding L c.2)) ∧
      winding N L s = integerVector (integerWinding N L s) ∧
      integerWinding N L s = ((cycles N L s).map (fun c => integerLoopWinding L c.2)).sum

def CycleCountMeasurableStatement : Prop :=
  ∀ (N : ℕ) (L : Length), Measurable (windingCount N L)

def CyclePackageStatement : Prop :=
  CycleDeletionStatement ∧ LoopSectorsStatement ∧ CycleWindingStatement ∧
    CycleCountMeasurableStatement

end SFLean.Full.Cycles
