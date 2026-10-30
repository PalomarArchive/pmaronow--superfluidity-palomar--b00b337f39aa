module

public import SFLean.Full.Contrib.AMM.Dict

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.AMM

def ColorMapsStatement : Prop :=
  ∀ a : Application, a.Valid → ∃ M : ColorMaps a, MapsLinked a M

def ColorSpectrumStatement : Prop :=
  ∀ a : Application, a.Valid →
    ∀ D : Fix2.SAND.SectorData (d := 3) a.pathJob.geometry,
    Fix2.SAND.PathDirichletLinked a.pathJob D.K →
    ∃ (J : Type) (_ : Countable J) (K : Thermal.Sandwich.Hamiltonian (Colored a) J),
      ColorHeatLinked a D K

def GradientOperatorStatement : Prop :=
  ∀ a : Application, a.Valid →
    ∃ G : Colored a →L[ℂ] Colored a, GradientLinked a G

def WeakProductStatement : Prop :=
  ∀ a : Application, a.Valid → ∀ M : ColorMaps a, MapsLinked a M →
    ∀ D : Fix2.SAND.SectorData (d := 3) a.pathJob.geometry,
    Fix2.SAND.PathDirichletLinked a.pathJob D.K →
    ∀ (J : Type) (K : Thermal.Sandwich.Hamiltonian (Colored a) J), ColorHeatLinked a D K →
    ∀ G, GradientLinked a G → Thermal.Sandwich.MultiplierProductRule K M.A G

def TiltedSpectrumStatement : Prop :=
  ∀ a : Application, a.Valid → ∀ M : ColorMaps a, MapsLinked a M →
    ∀ D : Fix2.SAND.SectorData (d := 3) a.pathJob.geometry,
    Fix2.SAND.PathDirichletLinked a.pathJob D.K →
    ∀ (J : Type) [Countable J] (K : Thermal.Sandwich.Hamiltonian (Colored a) J),
    ColorHeatLinked a D K → ∀ G, GradientLinked a G →
    Thermal.Sandwich.BoundedPerturbationSpectrumStatement K M.A G
      (Thermal.Slab.delta (SUPT.native a.q))

/-- A trace realization of fixed kernels, rather than a freely specified scalar trace. -/
def ProductRealizationStatement : Prop :=
  ∀ a : Application, a.Valid → ∀ M : ColorMaps a, MapsLinked a M →
    ∀ D : Fix2.SAND.SectorData (d := 3) a.pathJob.geometry,
    Fix2.SAND.PathDirichletLinked a.pathJob D.K →
    Thermal.Sandwich.SectorHeatKernelStatement a.pathJob.geometry D.K
      (Thermal.Slab.delta (SUPT.native a.q))
      (a.pathJob.sector (Thermal.Slab.delta (SUPT.native a.q))) →
    ∀ (I J : Type) [Countable I] [Countable J]
      (K₀ : Thermal.Sandwich.Hamiltonian (Original a) I)
      (K L : Thermal.Sandwich.Hamiltonian (Colored a) J),
    OriginalHeatLinked a K₀ → ColorHeatLinked a D K → ∀ G,
    ∃ (B : Type) (_ : Countable B) (_ : SFinite a.pathJob.law)
      (b : HilbertBasis B ℂ (Lp ℂ 2 a.pathJob.law))
      (T₀ T₁ : Lp ℂ 2 a.pathJob.law →L[ℂ] Lp ℂ 2 a.pathJob.law),
      Fix2.SAND.TraceRealization (slabData a M K₀ K L G) a.pathJob.law
        a.pathJob.outer a.pathJob.colored b (originalInclusion a) T₀ T₁
        (Thermal.Slab.beta (SUPT.native a.q) /
          (Thermal.Slab.beta (SUPT.native a.q)-Thermal.Slab.delta (SUPT.native a.q)))
        (Thermal.Slab.beta (SUPT.native a.q)/Thermal.Slab.delta (SUPT.native a.q))

def NativeProductTraceStatement : Prop :=
  SUPT.ProductTraceStatement → ∀ a : Application, a.Valid →
    Thermal.Sandwich.KernelProductTraceStatement.{0,0} a.pathJob.law

/-- Identification of a bounded-field symmetric heat trace with the finite mixed loop sum. -/
def TiltedLoopTraceStatement : Prop :=
  SUPT.ScalarFKStatement → SUPT.ProductTraceStatement →
    ∀ a : Application, a.Valid → Thermal.Slab.boundedField (SUPT.native a.q).geometry (field a) →
    ∀ M : ColorMaps a, MapsLinked a M →
    ∀ D : Fix2.SAND.SectorData (d := 3) a.pathJob.geometry,
    Fix2.SAND.PathDirichletLinked a.pathJob D.K →
    ∀ (J : Type) [Countable J] (K L : Thermal.Sandwich.Hamiltonian (Colored a) J),
    ColorHeatLinked a D K → ∀ G, GradientLinked a G → Thermal.Sandwich.HeatRegular L →
    Thermal.Sandwich.TiltedForm K L M.A G (Thermal.Slab.delta (SUPT.native a.q)) →
      coloredLoop a (field a) ≠ ⊤ ∧
      Thermal.Sandwich.heatTrace L (Thermal.Slab.beta (SUPT.native a.q)) =
        (coloredLoop a (field a)).toReal

end SFLean.Full.Contrib.AMM
