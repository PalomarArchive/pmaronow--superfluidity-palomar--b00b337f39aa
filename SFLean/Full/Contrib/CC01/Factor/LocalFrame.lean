module

public import SFLean.W.CC01.Factor.Frames

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.Contrib.CC01.Factor
open SFLean.Full.NCRI.Local SFLean.Full.W.CC01.Factor
open SFLean.Full.W.CC01.Dens (finiteClass)

def LocalFrameIdentityStatement : Prop :=
  ∀ p, standing p → ∀ L : Allocation p, ∀ σ : Equiv.Perm (Row p), ∀ yz : Cuts p,
    ∀ f : Marked p → ℝ≥0∞, Measurable f →
      (∑ τ ∈ finiteClass (agreesOutside p L) σ,
        ∫⁻ s, f (s,L) * allocationWeight p s L
          ∂slabComponent p τ yz) =
      ∫⁻ E, ∫⁻ z, f z * fiberWeight p L E z ∂(matchingRaw p E) ∂(frameComponent p L σ yz)

end SFLean.Full.Contrib.CC01.Factor
