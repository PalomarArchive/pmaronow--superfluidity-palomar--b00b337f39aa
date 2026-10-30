module

public import SFLean.W.CC01.Dens.Frames

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.Contrib.CC01.Dens
open SFLean.Full.Torus SFLean.Full.W.CC01.Dens

def LocalFrameIdentityStatement : Prop :=
  HalfEventsBorelStatement → EligibilityBorelStatement → AllocationBorelStatement →
  ExposureBorelStatement → AllocationWeightsInvariant →
  FiberEncodingStatement → PermutationExtensionStatement → SurvivalFactorizationStatement →
  ∀ p, standing p → ∀ L : Allocation p, ∀ σ : Equiv.Perm (Row p), ∀ yz : Cuts p,
    ∀ f : Marked p → ℝ≥0∞, Measurable f →
      (∑ τ ∈ finiteClass (agreesOutside p L) σ,
        ∫⁻ s, f (s,L) * allocationWeight p s L
          ∂SFLean.Full.W.F2LTO020.slabComponent p τ yz) =
      ∫⁻ E, ∫⁻ z, f z * fiberWeight p L E z ∂(matchingRaw p E) ∂(frameComponent p L σ yz)

end SFLean.Full.Contrib.CC01.Dens
