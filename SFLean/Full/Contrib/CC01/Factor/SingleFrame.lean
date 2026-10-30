module

public import SFLean.Full.Contrib.CC01.Factor.LocalFrame

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.Contrib.CC01.Factor
open SFLean.Full.NCRI.Local SFLean.Full.W.CC01.Factor

def SingleFrameIdentityStatement : Prop :=
  ∀ p, standing p → ∀ L : Allocation p, ∀ σ τ : Equiv.Perm (Row p),
    agreesOutside p L σ τ → ∀ yz : Cuts p,
    ∀ f : Marked p → ℝ≥0∞, Measurable f →
      (∫⁻ s, f (s,L) * allocationWeight p s L
        ∂slabComponent p τ yz) =
      ∫⁻ E, ∫⁻ z, f z * fiberWeight p L E z
        ∂(matchingMeasure p E τ) ∂(frameComponent p L σ yz)

end SFLean.Full.Contrib.CC01.Factor
