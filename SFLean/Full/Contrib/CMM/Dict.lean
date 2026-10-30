module

public import SFLean.Full.Contrib.CMM.Model

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.CMM

/-- A countable spectral resolution on the actual symmetric carrier. -/
def OriginalSpectrumStatement : Prop :=
  BHYP.FeynmanKacStatement → ∀ a : Application, a.Valid →
    ∃ (I : Type) (_ : Countable I) (K : Thermal.Sandwich.Hamiltonian (Original a) I),
      OriginalHeatLinked a K

/-- Compact smooth cores for the actual Euclidean or periodic color domains. -/
def SectorSpectrumStatement : Prop :=
  ∀ a : Application, a.Valid →
    ∃ D : Fix2.SAND.SectorData (d := 3) a.geometry,
      (∀ σ, Countable (D.index σ)) ∧ Fix2.SAND.PathDirichletLinked a D.K

/-- Transport of the supplied scalar FK instance to the native sector kernels. -/
def SectorFKDictionaryStatement : Prop :=
  BHYP.FeynmanKacStatement → ∀ a : Application, a.Valid →
    ∀ D : Fix2.SAND.SectorData (d := 3) a.geometry,
    Fix2.SAND.PathDirichletLinked a D.K →
    ∀ u : ℝ, 0 < u → Thermal.Sandwich.SectorHeatKernelStatement a.geometry
      D.K u (a.sector u)

/-- The original spectral trace is the positive-time path partition. -/
def OriginalTraceDictionaryStatement : Prop :=
  ∀ a : Application, a.Valid →
    ∀ (I : Type) [Countable I] (K : Thermal.Sandwich.Hamiltonian (Original a) I),
      OriginalHeatLinked a K →
      Thermal.Sandwich.heatTrace K (Thermal.Slab.beta a.q) =
        a.partitionReal

end SFLean.Full.Contrib.CMM
