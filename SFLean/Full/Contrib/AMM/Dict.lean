module

public import SFLean.Full.Contrib.AMM.Model

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.AMM
open SFLean.Full.Challenge.V2.Stiffness (SpatialData)

/-- The common native law is pushed to the literal frozen slab. -/
def CommonSlabDictionaryStatement : Prop :=
  ∀ s : SpatialData, SUPT.GoodSpatial s → ∀ q, SUPT.InRange s 3 q →
    (Thermal.Slab.commonPaths (SUPT.native q)).map (projected q) = SUPT.slab q

/-- Diameter is independent of the continuous lift used by the frozen definition. -/
def DiameterDictionaryStatement : Prop :=
  ∀ q : SUPT.Job, ∀ z : Thermal.Slab.SinglePath,
    SFLean.Full.Challenge.V2.Stiffness.Thermal.liftedDiameter (SUPT.length q)
      SFLean.Full.Defs.Paths.zeroTime SFLean.Full.Defs.Paths.oneTime
      ⟨fun u => SFLean.Full.Defs.Paths.project (SUPT.length q) (z u), by
        unfold SFLean.Full.Defs.Paths.project; fun_prop⟩ =
      Thermal.Slab.pathDiameter z

/-- The two meshes and both endpoint windows are identified on every real lift. -/
def RegularDictionaryStatement : Prop :=
  ∀ s : SpatialData, SUPT.GoodSpatial s → ∀ q, SUPT.InRange s 3 q →
    Thermal.Slab.scaleRanges (SUPT.spatial s) (SUPT.native q) →
    ∀ z : Thermal.Slab.SinglePath,
    (SFLean.Full.Challenge.V2.Stiffness.Thermal.regular (SUPT.length q) (SUPT.params s q 0)
      ⟨fun u => SFLean.Full.Defs.Paths.project (SUPT.length q) (z u), by
        unfold SFLean.Full.Defs.Paths.project; fun_prop⟩ ↔
      Thermal.Slab.regular (SUPT.spatial s) (SUPT.native q) z)

def StatisticDictionaryStatement : Prop :=
  DiameterDictionaryStatement → RegularDictionaryStatement →
    ∀ s : SpatialData, SUPT.GoodSpatial s → ∀ q, SUPT.InRange s 3 q →
    Thermal.Slab.scaleRanges (SUPT.spatial s) (SUPT.native q) → ∀ E A x,
    SUPT.statistic s q E A (projected q x) =
      Thermal.Slab.markedStatistic (SUPT.spatial s) (SUPT.native q) E (sites q A) x

def FrozenStatisticMeasurabilityStatement : Prop :=
  ∀ s : SpatialData, SUPT.GoodSpatial s → ∀ q, SUPT.InRange s 3 q →
    ∀ E A, Measurable (SUPT.statistic s q E A)

/-- A countable spectral resolution on the actual symmetric carrier. -/
def OriginalSpectrumStatement : Prop :=
  SUPT.ScalarFKStatement → ∀ a : Application, a.Valid →
    ∃ (I : Type) (_ : Countable I) (K : Thermal.Sandwich.Hamiltonian (Original a) I),
      OriginalHeatLinked a K

/-- Native real-representative smooth cores, with the periodic quotient understood literally. -/
def SectorSpectrumStatement : Prop :=
  ∀ a : Application, a.Valid →
    ∃ D : Fix2.SAND.SectorData (d := 3) a.pathJob.geometry,
      (∀ σ, Countable (D.index σ)) ∧ Fix2.SAND.PathDirichletLinked a.pathJob D.K

/-- Transport of the supplied scalar FK instance to the native sector kernels. -/
def SectorFKDictionaryStatement : Prop :=
  SUPT.ScalarFKStatement → ∀ a : Application, a.Valid →
    ∀ D : Fix2.SAND.SectorData (d := 3) a.pathJob.geometry,
    Fix2.SAND.PathDirichletLinked a.pathJob D.K →
    ∀ u : ℝ, 0 < u → Thermal.Sandwich.SectorHeatKernelStatement a.pathJob.geometry
      D.K u (a.pathJob.sector u)

/-- The original spectral trace is the positive-time path partition. -/
def OriginalTraceDictionaryStatement : Prop :=
  SUPT.ProductTraceStatement → ∀ a : Application, a.Valid →
    ∀ (I : Type) [Countable I] (K : Thermal.Sandwich.Hamiltonian (Original a) I),
      OriginalHeatLinked a K →
      Thermal.Sandwich.heatTrace K (Thermal.Slab.beta (SUPT.native a.q)) =
        a.pathJob.partitionReal

end SFLean.Full.Contrib.AMM
