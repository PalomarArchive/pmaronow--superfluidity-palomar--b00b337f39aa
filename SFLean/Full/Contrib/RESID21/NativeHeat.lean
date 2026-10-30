module

public import SFLean.Full.Contrib.AMM24.HalfKernel

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal BigOperators

namespace SFLean.Full.Contrib.RESID21

open SFLean.Full.Contrib.AMM SFLean.Full.Contrib.AMM24
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Defs.Paths (Start)

def halfTime (a : Application) : ℝ :=
  SFLean.Full.Thermal.Slab.beta (SFLean.Full.Contrib.SUPT.native a.q) / 2

/-- Native weighted FK on symmetric vectors, before permutation averaging. -/
def NativeTiltedHeatActionStatement : Prop :=
  SFLean.Full.Contrib.SUPT.ScalarFKStatement →
    ∀ a : Application, a.Valid →
    SFLean.Full.Thermal.Slab.boundedField
      (SFLean.Full.Contrib.SUPT.native a.q).geometry (field a) →
    ∀ M : ColorMaps a, MapsLinked a M →
    ∀ D : SFLean.Full.Fix2.SAND.SectorData (d := 3) a.pathJob.geometry,
    SFLean.Full.Fix2.SAND.PathDirichletLinked a.pathJob D.K →
    ∀ (J : Type) [Countable J] (K L : Hamiltonian (Colored a) J),
    ColorHeatLinked a D K → ∀ G, GradientLinked a G → HeatRegular L →
    TiltedForm K L M.A G (SFLean.Full.Thermal.Slab.delta
      (SFLean.Full.Contrib.SUPT.native a.q)) →
    ∀ f σ, ∀ᵐ X ∂sectorLaw a σ,
      ((colorInclusion a) (heat L (halfTime a) f) σ) X =
        ∫ Y, ((mixedFieldKernel a (field a) (halfTime a) σ X Y).toReal : ℂ) *
          ((colorInclusion a) f σ) Y ∂sectorLaw a σ

end SFLean.Full.Contrib.RESID21
