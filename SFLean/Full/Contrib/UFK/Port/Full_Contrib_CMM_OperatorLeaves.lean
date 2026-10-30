module

public import SFLean.Full.Contrib.CMM.OperatorLeaves
public import SFLean.W.UFK.Base

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.UFK
open SFLean.Full.Contrib.CMM


open MeasureTheory Set
open scoped ENNReal BigOperators

/-- Identification of a bounded-field symmetric heat trace with the finite mixed loop sum. -/
def P_Contrib_CMM_TiltedLoopTraceStatement : Prop :=
  SFLean.Full.Contrib.UFK.BasisStatement → 
    ∀ a : _root_.SFLean.Full.Contrib.CMM.Application, a.Valid → _root_.SFLean.Full.Thermal.Slab.boundedField a.q.geometry (_root_.SFLean.Full.Contrib.CMM.field a) →
    ∀ M : _root_.SFLean.Full.Contrib.CMM.ColorMaps a, _root_.SFLean.Full.Contrib.CMM.MapsLinked a M →
    ∀ D : _root_.SFLean.Full.Fix2.SAND.SectorData (d := 3) a.geometry,
    _root_.SFLean.Full.Fix2.SAND.PathDirichletLinked a D.K →
    ∀ (J : Type) [_root_.Countable J] (K L : _root_.SFLean.Full.Thermal.Sandwich.Hamiltonian (_root_.SFLean.Full.Contrib.CMM.Colored a) J),
    _root_.SFLean.Full.Contrib.CMM.ColorHeatLinked a D K → ∀ G, _root_.SFLean.Full.Contrib.CMM.GradientLinked a G → _root_.SFLean.Full.Thermal.Sandwich.HeatRegular L →
    _root_.SFLean.Full.Thermal.Sandwich.TiltedForm K L M.A G (_root_.SFLean.Full.Thermal.Slab.delta a.q) →
      _root_.SFLean.Full.Contrib.CMM.coloredLoop a (_root_.SFLean.Full.Contrib.CMM.field a) ≠ ⊤ ∧
      _root_.SFLean.Full.Thermal.Sandwich.heatTrace L (_root_.SFLean.Full.Thermal.Slab.beta a.q) =
        (_root_.SFLean.Full.Contrib.CMM.coloredLoop a (_root_.SFLean.Full.Contrib.CMM.field a)).toReal

end SFLean.Full.Contrib.UFK
