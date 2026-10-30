module

public import SFLean.Full.Contrib.DEDUP02.ContainerHeat

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.RESID219
open SFLean.Full.Thermal.Energy

abbrev ProductIndex (j : ℕ) := Fin j → ℕ

def productEnergy (a : ℕ → ℝ) {j : ℕ} (m : ProductIndex j) : ℝ :=
  ∑ i, a (m i)

/-- A discrete one-particle spectrum, with its finite real levels identified. -/
def OneParticleDiscreteSpectrumStatement : Prop :=
  ∀ U : Set Point, geometryValid (.container U) →
    ∃ a : ℕ → ℝ, (∀ k, 0 ≤ a k) ∧ Tendsto a atTop atTop ∧
      ∀ k, minmaxOn (formDomain (.container U) (-1) 1 univ false) kinetic k =
        (a k : EReal)

/-- Product coordinates preserve the scalar norm and satisfy the finite energy
Bessel inequalities on the closed labelled form domain. -/
def ProductCoordinateExpansionStatement : Prop :=
  ∀ U : Set Point, geometryValid (.container U) →
    ∀ a : ℕ → ℝ,
      (∀ k, minmaxOn (formDomain (.container U) (-1) 1 univ false) kinetic k =
        (a k : EReal)) →
    ∀ j : ℕ, 2 ≤ j →
      ∃ c : Scalar (.container U) j →ₗ[ℂ] (ProductIndex j → ℂ),
        ∀ u ∈ formDomain (.container U) (-1) j univ false,
          HasSum (fun m => ‖c u.1 m‖ ^ 2) (‖u.1‖ ^ 2) ∧
          ∀ S : Finset (ProductIndex j),
            ∑ m ∈ S, productEnergy a m * ‖c u.1 m‖ ^ 2 ≤ kinetic u

end SFLean.Full.Contrib.RESID219
