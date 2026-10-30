module

public import SFLean.W.CC01.OldLabel.Rows
public import SFLean.W.F2OP001.KernelRows

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.CC01.OldLabel
open SFLean.Full.Operators SFLean.Full.Normal SFLean.Full.Defs
open SFLean.Full.W.CC01.OldLabel

def OldLabelRowCarrierStatement : Prop :=
  ∀ (n : ℕ) (L : Length) (a : ℝ) (β : Paths.Duration),
    0 < a → (torusAllowed (n + 1) L a).Nonempty →
      ∀ᵐ X ∂torusLaw (n + 1) L,
        oldKernelRow n L a (Paths.halfDuration β) X ∈
          physicalSpace (distinguishedDomain n L a)

def OldLabelRowCoefficientStatement : Prop :=
  ∀ (n : ℕ) (L : Length) (a : ℝ) (β : Paths.Duration),
    0 < a → (torusAllowed (n + 1) L a).Nonempty → ∀ j,
      ∀ᵐ X ∂torusLaw (n + 1) L,
        ‖inner ℂ (oldKernelRow n L a (Paths.halfDuration β) X)
          (scalar (distinguishedEigenJet n L a j))‖ ^ 2 =
        Real.exp (-(Paths.halfDuration β).val *
          (minmax scalar (distinguishedDomain n L a) kinetic j).toReal) ^ 2 *
            ‖scalar (distinguishedEigenJet n L a j) X‖ ^ 2

def BoseRowCoefficientStatement : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ (L : Length) (a : ℝ) (β : Paths.Duration),
    0 < a → (torusAllowed N L a).Nonempty → ∀ j,
      ∀ᵐ X ∂torusLaw N L,
        ‖inner ℂ (SFLean.Full.W.F2OP001.boseKernelRow N L a (Paths.halfDuration β) X)
          (scalar (spectralJets (torusFormDomain N L a) kinetic kineticPair j))‖ ^ 2 =
        Real.exp (-(Paths.halfDuration β).val *
          (minmax scalar (torusFormDomain N L a) kinetic j).toReal) ^ 2 *
            ‖scalar (spectralJets (torusFormDomain N L a) kinetic kineticPair j) X‖ ^ 2

end SFLean.Full.Contrib.CC01.OldLabel
