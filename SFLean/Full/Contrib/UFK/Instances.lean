module

public import SFLean.Full.Contrib.BHYP.FeynmanKac

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.UFK
open BHYP

/-- The only diffusion speeds used by the thermal comparison. -/
def Rates13 {N : ℕ} (κ : Operators.Direction N → ℝ) : Prop :=
  ∀ p, κ p = 1 ∨ κ p = 3

/-- Labelled, bounded Euclidean domains in the physical configuration dimension. -/
def EuclideanStatement : Prop :=
  ∀ (N : ℕ) (κ : Operators.Direction N → ℝ), Rates13 κ →
    ∀ G : Set (Euclidean (Operators.Direction N)), IsOpen G → Bornology.IsBounded G →
    ∀ V : Euclidean (Operators.Direction N) → ℝ, Measurable V →
    ∀ M : ℝ, 0 ≤ M → (∀ x, |V x| ≤ M) →
      KernelEnergyStatement (euclideanLaw (Operators.Direction N))
        (euclideanFormDomain (Operators.Direction N) G)
        (scalarForm (euclideanLaw (Operators.Direction N)) κ V)
        (euclideanKernel (Operators.Direction N) κ G V) M

/-- Labelled flat tori in the same dimension, with the same two speeds. -/
def PeriodicStatement : Prop :=
  ∀ (N : ℕ) (L : Operators.Length) (κ : Operators.Direction N → ℝ), Rates13 κ →
    ∀ G : Set (Periodic (Operators.Direction N) L), IsOpen G →
    ∀ V : Periodic (Operators.Direction N) L → ℝ, Measurable V →
    ∀ M : ℝ, 0 ≤ M → (∀ x, |V x| ≤ M) →
      (∀ t x y, periodicMass (Operators.Direction N) L κ G V t x y ≠ ⊤) ∧
      KernelEnergyStatement (periodicLaw (Operators.Direction N) L)
        (periodicFormDomain (Operators.Direction N) L G)
        (scalarForm (periodicLaw (Operators.Direction N) L) κ V)
        (periodicKernel (Operators.Direction N) L κ G V) M

/-- A convenient pair of independent scalar inputs, with no container clause. -/
def BasisStatement : Prop := EuclideanStatement ∧ PeriodicStatement

end SFLean.Full.Contrib.UFK
