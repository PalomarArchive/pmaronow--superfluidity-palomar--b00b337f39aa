module

public import SFLean.Full.Contrib.RESID4.Native

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.Contrib.RESID415S
open SFLean.Full.Thermal.Energy

/-- The closed ray of real nonnegative complex numbers. -/
def Nonnegative (z : ℂ) : Prop := z.im = 0 ∧ 0 ≤ z.re

/-- A weak maximum principle for the shifted native labelled form.
This concerns a single elliptic equation and contains no heat kernel or series. -/
def NativeWeakMaximumStatement : Prop :=
  ∀ g : Geometry, geometryValid g → ∀ (r : ℝ) (j : ℕ) (W : Point → ℝ),
    0 < r → 0 < j → boundedField W →
    ∀ M : ℝ, 0 ≤ M → (∀ x, W x ≤ M) →
    ∀ c : ℝ, 1 + (j : ℝ) * M ≤ c →
    ∀ (f : Scalar g j) (u : Jet g j),
      (∀ᵐ X ∂configLaw g j, Nonnegative (f X)) →
      u ∈ formDomain g r j univ false →
      (∀ z ∈ formDomain g r j univ false,
        formPair W z u + (c : ℂ) * inner ℂ z.1 u.1 = inner ℂ z.1 f) →
      ∀ᵐ X ∂configLaw g j, Nonnegative (u.1 X)

end SFLean.Full.Contrib.RESID415S
