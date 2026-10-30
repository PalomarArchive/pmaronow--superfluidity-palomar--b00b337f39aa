module

public import SFLean.Full.Contrib.CMM24.HalfKernel

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal BigOperators

namespace SFLean.Full.Contrib.CMM24

open SFLean.Full.Contrib.CMM
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Defs.Paths (Start)

def halfTime (a : Application) : ℝ :=
  SFLean.Full.Thermal.Slab.beta a.q / 2

/-- Native weighted FK on symmetric vectors, before permutation averaging. -/
def NativeTiltedHeatActionStatement : Prop :=
  SFLean.Full.Contrib.BHYP.FeynmanKacStatement →
    ∀ a : Application, a.Valid →
    SFLean.Full.Thermal.Slab.boundedField
      a.q.geometry (field a) →
    ∀ M : ColorMaps a, MapsLinked a M →
    ∀ D : SFLean.Full.Fix2.SAND.SectorData (d := 3) a.geometry,
    SFLean.Full.Fix2.SAND.PathDirichletLinked a D.K →
    ∀ (J : Type) [Countable J] (K L : Hamiltonian (Colored a) J),
    ColorHeatLinked a D K → ∀ G, GradientLinked a G → HeatRegular L →
    TiltedForm K L M.A G (SFLean.Full.Thermal.Slab.delta
      a.q) →
    ∀ f σ, ∀ᵐ X ∂sectorLaw a σ,
      Integrable (fun Y =>
        ((mixedFieldKernel a (field a) (halfTime a) σ X Y).toReal : ℂ) *
          ((colorInclusion a) f σ) Y) (sectorLaw a σ) ∧
      ((colorInclusion a) (heat L (halfTime a) f) σ) X =
        ∫ Y, ((mixedFieldKernel a (field a) (halfTime a) σ X Y).toReal : ℂ) *
          ((colorInclusion a) f σ) Y ∂sectorLaw a σ

end SFLean.Full.Contrib.CMM24
