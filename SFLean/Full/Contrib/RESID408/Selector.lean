module

public import SFLean.Full.Contrib.RESID4.Native

@[expose] public section

noncomputable section

open MeasureTheory

namespace SFLean.Full.Contrib.RESID408

open SFLean.Full.Thermal.Energy

/-- Joint regularity of the fixed scalar L2 representative along an almost
strongly measurable L2-valued map. This is a selector property, independent of
series or any thermal construction. -/
def SelectedEvaluationStatement : Prop :=
  ∀ (g : Geometry) (j : ℕ) (f : Config j → Scalar g j),
    AEStronglyMeasurable f (configLaw g j) →
    AEMeasurable (fun p : Config j × Config j => f p.1 p.2)
      ((configLaw g j).prod (configLaw g j))

end SFLean.Full.Contrib.RESID408
