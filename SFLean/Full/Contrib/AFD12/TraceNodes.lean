module

public import SFLean.Full.Thermal.Energy.EntropyInterface

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.Contrib.AFD12
open SFLean.Full.Thermal.Energy

/-- A native one-particle estimate with the coefficient selected first. -/
def LocalHeatStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ OneParticleHeatStatement (1/3) C

/-- Finite orthonormal Bose families are controlled by the ideal grand trace.
This statement concerns jets and contains no state weights or entropy. -/
def BoseFamilyTraceStatement : Prop :=
  ∀ g, geometryValid g → ∀ (r : ℝ) (j : ℕ) (O : Set Point), IsOpen O →
    pointLaw g (physicalRegion g ∩ O) ≠ ⊤ → ∀ T : ℝ, 0 < T →
    (∀ m : ℕ, idealHeatSum g O (1/3) (T/(m+1 : ℝ)) ≠ ⊤) →
    Summable (idealGrandTerm g O (1/3) T) →
    ∀ (s : Finset ℕ) (v : ℕ → Jet g j),
      (∀ k ∈ s, v k ∈ formDomain g r j O true ∧ ‖(v k).1‖ = 1) →
      (∀ k ∈ s, ∀ l ∈ s, k ≠ l → inner ℂ (v k).1 (v l).1 = 0) →
      (∑ k ∈ s, Real.exp (-((1/3 : ℝ)/T) * kinetic (v k))) ≤
        Real.exp ((j : ℝ) + ∑' m, idealGrandTerm g O (1/3) T m)

end SFLean.Full.Contrib.AFD12
