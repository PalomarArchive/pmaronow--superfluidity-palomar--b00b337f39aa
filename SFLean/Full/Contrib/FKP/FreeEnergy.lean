module

public import SFLean.W.CC01.CFK.LaplaceBounds
public import SFLean.W.CC01.CFK.GaussianTaylor

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology

namespace SFLean.Full.Contrib.FKP

open SFLean.Full.W.CC01.CFK

/-- The squared free Gaussian increment, with both laws specified. -/
def freeIncrementEnergy (N : ℕ) (t : ℝ) (g : ContainerL2 N) : ℝ≥0∞ :=
  ∫⁻ X, ∫⁻ Z, ENNReal.ofReal
    (‖g (X + Real.sqrt (2 * t) • Z) - g X‖ ^ 2)
      ∂ProbabilityTheory.stdGaussian (Ambient N) ∂ambientLaw N

/-- A whole-space graph characterization, with no boundary condition to identify. -/
def FreeGaussianGraphLiftStatement : Prop :=
  ∀ (N : ℕ) (g : ContainerL2 N),
    (∀ σ : Equiv.Perm (Fin N),
      (fun X => g (ambientPermute σ X)) =ᵐ[ambientLaw N] g) →
    ∀ C : ℝ, 0 ≤ C →
      (∀ n : ℕ, freeIncrementEnergy N (generatorTime n) g ≤
        ENNReal.ofReal (2 * C * generatorTime n)) →
      ∃ u : ContainerJet N, u ∈ containerFormDomain N Set.univ (-1) ∧
        scalar u = g ∧ ‖u‖ ^ 2 ≤ ‖g‖ ^ 2 + C

/-- Endpoint isometries and a survival indicator give this comparison for complex data. -/
def ContainerFreeIncrementComparisonStatement : Prop :=
  ∀ (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (t : ℝ), 0 < t →
    ∀ g : containerSpace N U a,
      freeIncrementEnergy N t (g : ContainerL2 N) ≤
        ENNReal.ofReal
          (4 * (‖g‖ ^ 2 - (inner ℂ g (transition N U a hU hb t g)).re))

end SFLean.Full.Contrib.FKP
