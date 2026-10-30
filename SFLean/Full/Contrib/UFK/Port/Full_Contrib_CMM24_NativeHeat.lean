module

public import SFLean.Full.Contrib.CMM24.NativeHeat
public import SFLean.W.UFK.Base

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.UFK
open SFLean.Full.Contrib.CMM24


set_option autoImplicit false
open MeasureTheory
open scoped ENNReal BigOperators


open SFLean.Full.Contrib.CMM
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Defs.Paths (Start)

/-- Native weighted FK on symmetric vectors, before permutation averaging. -/
def P_Contrib_CMM24_NativeTiltedHeatActionStatement : Prop :=
  SFLean.Full.Contrib.UFK.BasisStatement →
    ∀ a : _root_.SFLean.Full.Contrib.CMM.Application, a.Valid →
    _root_.SFLean.Full.Thermal.Slab.boundedField
      a.q.geometry (_root_.SFLean.Full.Contrib.CMM.field a) →
    ∀ M : _root_.SFLean.Full.Contrib.CMM.ColorMaps a, _root_.SFLean.Full.Contrib.CMM.MapsLinked a M →
    ∀ D : _root_.SFLean.Full.Fix2.SAND.SectorData (d := 3) a.geometry,
    _root_.SFLean.Full.Fix2.SAND.PathDirichletLinked a D.K →
    ∀ (J : Type) [_root_.Countable J] (K L : _root_.SFLean.Full.Thermal.Sandwich.Hamiltonian (_root_.SFLean.Full.Contrib.CMM.Colored a) J),
    _root_.SFLean.Full.Contrib.CMM.ColorHeatLinked a D K → ∀ G, _root_.SFLean.Full.Contrib.CMM.GradientLinked a G → _root_.SFLean.Full.Thermal.Sandwich.HeatRegular L →
    _root_.SFLean.Full.Thermal.Sandwich.TiltedForm K L M.A G (_root_.SFLean.Full.Thermal.Slab.delta
      a.q) →
    ∀ f σ, ∀ᵐ X ∂_root_.SFLean.Full.Contrib.CMM24.sectorLaw a σ,
      _root_.MeasureTheory.Integrable (fun Y =>
        ((_root_.SFLean.Full.Contrib.CMM.mixedFieldKernel a (_root_.SFLean.Full.Contrib.CMM.field a) (_root_.SFLean.Full.Contrib.CMM24.halfTime a) σ X Y).toReal : ℂ) *
          ((_root_.SFLean.Full.Contrib.CMM.colorInclusion a) f σ) Y) (_root_.SFLean.Full.Contrib.CMM24.sectorLaw a σ) ∧
      ((_root_.SFLean.Full.Contrib.CMM.colorInclusion a) (_root_.SFLean.Full.Thermal.Sandwich.heat L (_root_.SFLean.Full.Contrib.CMM24.halfTime a) f) σ) X =
        ∫ Y, ((_root_.SFLean.Full.Contrib.CMM.mixedFieldKernel a (_root_.SFLean.Full.Contrib.CMM.field a) (_root_.SFLean.Full.Contrib.CMM24.halfTime a) σ X Y).toReal : ℂ) *
          ((_root_.SFLean.Full.Contrib.CMM.colorInclusion a) f σ) Y ∂_root_.SFLean.Full.Contrib.CMM24.sectorLaw a σ

end SFLean.Full.Contrib.UFK
