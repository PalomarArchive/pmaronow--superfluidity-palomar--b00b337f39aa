module

public import SFLean.Full.Contrib.ACAL.Energy

@[expose] public section

noncomputable section
open scoped BigOperators

namespace SFLean.Full.Contrib.ACAL19
open SFLean.Full.Thermal.Energy

/-- Finite compressions of the free Bose heat operator dominate the exponential
Rayleigh sums of hard-core jets. The grand series uses fugacity `exp (-1)`.
This statement contains no entropy or state-validity conclusion. -/
def BosonicHeatCompressionStatement : Prop :=
  ∀ a : ℝ, 0 < a → ∀ g, geometryValid g → ∀ r j, 0 < j → ∀ O : Set Point,
    IsOpen O → pointLaw g (physicalRegion g ∩ O) ≠ ⊤ → ∀ T : ℝ, 0 < T →
    (∀ m : ℕ, idealHeatSum g O a (T / (m + 1 : ℝ)) ≠ ⊤) →
    Summable (idealGrandTerm g O a T) →
    ∀ I : Set ℕ, ∀ v : I → Jet g j,
      (∀ i, v i ∈ formDomain g r j O true) →
      Orthonormal ℂ (fun i => (v i).1) → ∀ s : Finset I,
        (∑ i ∈ s, Real.exp (-a * kinetic (v i) / T)) ≤
          Real.exp ((j : ℝ) + ∑' m, idealGrandTerm g O a T m)

end SFLean.Full.Contrib.ACAL19
