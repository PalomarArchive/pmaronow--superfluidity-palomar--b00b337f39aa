module

public import SFLean.Full.Contrib.CC01.Dens.LocalFrame

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.Contrib.CC01.Dens
open SFLean.Full.Torus SFLean.Full.W.CC01.Dens

def SingleFrameIdentityStatement : Prop :=
  HalfEventsBorelStatement → EligibilityBorelStatement → AllocationBorelStatement →
  ExposureBorelStatement → AllocationWeightsInvariant →
  FiberEncodingStatement → PermutationExtensionStatement → SurvivalFactorizationStatement →
  ∀ p, standing p → ∀ L : Allocation p, ∀ σ τ : Equiv.Perm (Row p),
    agreesOutside p L σ τ → ∀ yz : Cuts p,
    ∀ f : Marked p → ℝ≥0∞, Measurable f →
      (∫⁻ s, f (s,L) * allocationWeight p s L
        ∂SFLean.Full.W.F2LTO020.slabComponent p τ yz) =
      ∫⁻ E, ∫⁻ z, f z * fiberWeight p L E z
        ∂(matchingMeasure p E τ) ∂(frameComponent p L σ yz)

end SFLean.Full.Contrib.CC01.Dens
