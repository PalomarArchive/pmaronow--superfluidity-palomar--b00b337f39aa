module

public import SFLean.Full.Torus.Exposure

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.Contrib.CC01.Dens
open SFLean.Full.Torus

/-- The remaining physical identity only tests measurable rectangles. -/
def ExposureRectanglesStatement : Prop :=
  HalfEventsBorelStatement → EligibilityBorelStatement → AllocationBorelStatement →
  ExposureBorelStatement → AllocationWeightsInvariant →
  FiberEncodingStatement → PermutationExtensionStatement → SurvivalFactorizationStatement →
  ∀ p, standing p → ∃ νref : Measure (Exposed p),
    ∀ U : Set (Exposed p), MeasurableSet U →
    ∀ V : Set (Marked p), MeasurableSet V →
      markedSlab p ((expose p ⁻¹' U) ∩ V) = ∫⁻ E in U, matchingRaw p E V ∂νref

end SFLean.Full.Contrib.CC01.Dens
