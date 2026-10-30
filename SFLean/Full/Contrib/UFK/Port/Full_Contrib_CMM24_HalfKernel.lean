module

public import SFLean.Full.Contrib.CMM24.HalfKernel
public import SFLean.W.UFK.Base

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.UFK
open SFLean.Full.Contrib.CMM24


set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal BigOperators


open SFLean.Full.Contrib.CMM
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Defs.Paths (R3 Start)

/-- Weighted native FK and restriction to the simultaneous symmetric carrier,
at the one positive half-time needed by the loop calculation. -/
def P_Contrib_CMM24_TiltedHalfKernelStatement : Prop :=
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
    ∃ r : _root_.SFLean.Full.Thermal.Sandwich.Assignment a.q.N (a.nstar + 1) → _root_.SFLean.Full.Defs.Paths.Start a.q.N → _root_.SFLean.Full.Contrib.CMM.Colored a,
      _root_.SFLean.Full.Contrib.CMM24.HalfRowsLinked a (_root_.SFLean.Full.Contrib.CMM.field a)
        (_root_.SFLean.Full.Thermal.Slab.beta a.q / 2) r ∧
      ∀ f σ, ∀ᵐ X ∂_root_.SFLean.Full.Contrib.CMM24.sectorLaw a σ,
        _root_.Inner.inner ℂ (r σ X) f =
          ((_root_.SFLean.Full.Contrib.CMM.colorInclusion a)
            (_root_.SFLean.Full.Thermal.Sandwich.heat L (_root_.SFLean.Full.Thermal.Slab.beta
              a.q / 2) f) σ) X

end SFLean.Full.Contrib.UFK
