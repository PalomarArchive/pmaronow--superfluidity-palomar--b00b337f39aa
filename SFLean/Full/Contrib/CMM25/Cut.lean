module

public import SFLean.Full.Contrib.CMM.TraceLeaves
public import SFLean.W.AMM25.LoopLaw

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.Contrib.CMM25
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab

/-- The canonical configuration at a time cut of the concrete weighted Bose loop. -/
def LoopCutMarginalStatement : Prop :=
  ∀ q : Parameters, basicRanges q → CanonicalPositivityStatement q →
    ∀ J, 0 < J → J ≤ q.N → ∀ V, boundedField q.geometry V →
      ∀ᵐ t ∂timeLaw,
        (W.AMM25.normalizedLoopMeasure q J V).map
          (fun x => configurationAt q.geometry x (clampTime t)) =
          fieldEquilibrium q J V

end SFLean.Full.Contrib.CMM25
