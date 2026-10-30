module

public import SFLean.Full.Contrib.CMM.Dict

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.CMM

def ColorMapsStatement : Prop :=
  ∀ a : Application, a.Valid → ∃ M : ColorMaps a, MapsLinked a M

def ColorSpectrumStatement : Prop :=
  ∀ a : Application, a.Valid →
    ∀ D : Fix2.SAND.SectorData (d := 3) a.geometry,
    Fix2.SAND.PathDirichletLinked a D.K →
    ∃ (J : Type) (_ : Countable J) (K : Thermal.Sandwich.Hamiltonian (Colored a) J),
      ColorHeatLinked a D K

def GradientOperatorStatement : Prop :=
  ∀ a : Application, a.Valid →
    ∃ G : Colored a →L[ℂ] Colored a, GradientLinked a G

def WeakProductStatement : Prop :=
  ∀ a : Application, a.Valid → ∀ M : ColorMaps a, MapsLinked a M →
    ∀ D : Fix2.SAND.SectorData (d := 3) a.geometry,
    Fix2.SAND.PathDirichletLinked a D.K →
    ∀ (J : Type) (K : Thermal.Sandwich.Hamiltonian (Colored a) J), ColorHeatLinked a D K →
    ∀ G, GradientLinked a G → Thermal.Sandwich.MultiplierProductRule K M.A G

def TiltedSpectrumStatement : Prop :=
  ∀ a : Application, a.Valid → ∀ M : ColorMaps a, MapsLinked a M →
    ∀ D : Fix2.SAND.SectorData (d := 3) a.geometry,
    Fix2.SAND.PathDirichletLinked a D.K →
    ∀ (J : Type) [Countable J] (K : Thermal.Sandwich.Hamiltonian (Colored a) J),
    ColorHeatLinked a D K → ∀ G, GradientLinked a G →
    Thermal.Sandwich.BoundedPerturbationSpectrumStatement K M.A G
      (Thermal.Slab.delta a.q)

/-- A trace realization of fixed kernels, rather than a freely specified scalar trace. -/
def ProductRealizationStatement : Prop :=
  ∀ a : Application, a.Valid → ∀ M : ColorMaps a, MapsLinked a M →
    ∀ D : Fix2.SAND.SectorData (d := 3) a.geometry,
    Fix2.SAND.PathDirichletLinked a D.K →
    Thermal.Sandwich.SectorHeatKernelStatement a.geometry D.K
      (Thermal.Slab.delta a.q)
      (a.sector (Thermal.Slab.delta a.q)) →
    ∀ (I J : Type) [Countable I] [Countable J]
      (K₀ : Thermal.Sandwich.Hamiltonian (Original a) I)
      (K L : Thermal.Sandwich.Hamiltonian (Colored a) J),
    OriginalHeatLinked a K₀ → ColorHeatLinked a D K → ∀ G,
    ∃ (B : Type) (_ : Countable B) (_ : SFinite a.law)
      (b : HilbertBasis B ℂ (Lp ℂ 2 a.law))
      (T₀ T₁ : Lp ℂ 2 a.law →L[ℂ] Lp ℂ 2 a.law),
      Fix2.SAND.TraceRealization (slabData a M K₀ K L G) a.law
        a.outer a.colored b (originalInclusion a) T₀ T₁
        (Thermal.Slab.beta a.q /
          (Thermal.Slab.beta a.q-Thermal.Slab.delta a.q))
        (Thermal.Slab.beta a.q/Thermal.Slab.delta a.q)

def NativeProductTraceStatement : Prop :=
   ∀ a : Application, a.Valid →
    Thermal.Sandwich.KernelProductTraceStatement.{0,0} a.law

/-- Identification of a bounded-field symmetric heat trace with the finite mixed loop sum. -/
def TiltedLoopTraceStatement : Prop :=
  BHYP.FeynmanKacStatement → 
    ∀ a : Application, a.Valid → Thermal.Slab.boundedField a.q.geometry (field a) →
    ∀ M : ColorMaps a, MapsLinked a M →
    ∀ D : Fix2.SAND.SectorData (d := 3) a.geometry,
    Fix2.SAND.PathDirichletLinked a D.K →
    ∀ (J : Type) [Countable J] (K L : Thermal.Sandwich.Hamiltonian (Colored a) J),
    ColorHeatLinked a D K → ∀ G, GradientLinked a G → Thermal.Sandwich.HeatRegular L →
    Thermal.Sandwich.TiltedForm K L M.A G (Thermal.Slab.delta a.q) →
      coloredLoop a (field a) ≠ ⊤ ∧
      Thermal.Sandwich.heatTrace L (Thermal.Slab.beta a.q) =
        (coloredLoop a (field a)).toReal

end SFLean.Full.Contrib.CMM
