module

public import SFLean.Full.Contrib.AFD12.TraceNodes

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.Contrib.AFD12
open SFLean.Full.Thermal.Energy

/-- Only positive particle sectors require the ideal Bose trace comparison. -/
def PositiveBoseFamilyTraceStatement : Prop :=
  ∀ g, geometryValid g → ∀ (r : ℝ) (j : ℕ), 0 < j →
    ∀ O : Set Point, IsOpen O → pointLaw g (physicalRegion g ∩ O) ≠ ⊤ →
    ∀ T : ℝ, 0 < T →
    (∀ m : ℕ, idealHeatSum g O (1/3) (T/(m+1 : ℝ)) ≠ ⊤) →
    Summable (idealGrandTerm g O (1/3) T) →
    ∀ (s : Finset ℕ) (v : ℕ → Jet g j),
      (∀ k ∈ s, v k ∈ formDomain g r j O true ∧ ‖(v k).1‖ = 1) →
      (∀ k ∈ s, ∀ l ∈ s, k ≠ l → inner ℂ (v k).1 (v l).1 = 0) →
      (∑ k ∈ s, Real.exp (-((1/3 : ℝ)/T) * kinetic (v k))) ≤
        Real.exp ((j : ℝ) + ∑' m, idealGrandTerm g O (1/3) T m)

end SFLean.Full.Contrib.AFD12
