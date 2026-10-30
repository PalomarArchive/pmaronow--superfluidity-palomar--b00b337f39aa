module

public import SFLean.Full.Surgery.FubiniNodes
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SFLean.Full.W.SGW010

open SFLean.Full.Surgery SFLean.SkeletonB

/-- Conditional sections and signed Fubini for the full composition-product law. -/
theorem AbsoluteSectionsStatement_holds (S : SurgeryModel) :
    SFLean.Full.Surgery.AbsoluteSectionsStatement S := by
  intro hm hskel a b hf
  rcases hm with ⟨_, _, _, _, _, hν, _, _, _, hcond, _⟩
  let : IsProbabilityMeasure S.ν := hν
  let : IsProbabilityMeasure S.skelLaw := hskel
  let : IsMarkovKernel S.cond := hcond
  have h := (Measure.integrable_compProd_iff hf.aestronglyMeasurable).1 hf
  exact ⟨h.2, h.1, Measure.integral_compProd hf⟩

end SFLean.Full.W.SGW010
