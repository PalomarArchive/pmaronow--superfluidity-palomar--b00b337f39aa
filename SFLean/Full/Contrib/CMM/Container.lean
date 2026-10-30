module

public import SFLean.Full.Contrib.CMM.TraceLeaves
public import SFLean.Full.Contrib.SUPC.Measurability

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.CMM
open SFLean.Full.Challenge.V2.Stiffness (SpatialData)

/-- Equality of the two prescribed container laws, with no choice of a replacement law. -/
def CommonSlabDictionaryStatement : Prop :=
  ∀ s : SpatialData, SUPC.GoodSpatialC s → ∀ q, SUPC.InRange s 3 q →
    Thermal.Slab.commonPaths (SUPC.native q) = SUPC.slab q

/-- The two Euclidean diameter conventions agree on each rescaled interval. -/
def DiameterDictionaryStatement : Prop :=
  ∀ a b : SFLean.Full.Defs.Paths.Time, ∀ z : Thermal.Slab.SinglePath,
    SFLean.Full.Challenge.V2.Stiffness.Thermal.euclideanDiameter a b z =
      Thermal.Slab.diameterOn a.val b.val z

def RegularDictionaryStatement : Prop :=
  ∀ s : SpatialData, SUPC.GoodSpatialC s → ∀ q, SUPC.InRange s 3 q →
    Thermal.Slab.scaleRanges (SUPT.spatial s) (SUPC.native q) →
    ∀ z : Thermal.Slab.SinglePath,
    (SFLean.Full.Challenge.V2.Stiffness.Thermal.regularLift (SUPC.params s q 0) z ↔
      Thermal.Slab.regular (SUPT.spatial s) (SUPC.native q) z)

def StatisticDictionaryStatement : Prop :=
  ∀ s : SpatialData, SUPC.GoodSpatialC s → ∀ q, SUPC.InRange s 3 q →
    Thermal.Slab.scaleRanges (SUPT.spatial s) (SUPC.native q) → ∀ E A x,
    SUPC.statistic s q E A x =
      Thermal.Slab.markedStatistic (SUPT.spatial s) (SUPC.native q) E A x

def FrozenStatisticMeasurabilityStatement : Prop :=
  ∀ s : SpatialData, SUPC.GoodSpatialC s → ∀ q, SUPC.InRange s 3 q →
    ∀ E A, Measurable (SUPC.statistic s q E A)

end SFLean.Full.Contrib.CMM
