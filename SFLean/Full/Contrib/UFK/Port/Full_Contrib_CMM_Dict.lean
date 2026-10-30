module

public import SFLean.Full.Contrib.CMM.Dict
public import SFLean.W.UFK.Base

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.UFK
open SFLean.Full.Contrib.CMM


open MeasureTheory Set
open scoped ENNReal BigOperators

/-- A countable spectral resolution on the actual symmetric carrier. -/
def P_Contrib_CMM_OriginalSpectrumStatement : Prop :=
  SFLean.Full.Contrib.UFK.BasisStatement → ∀ a : _root_.SFLean.Full.Contrib.CMM.Application, a.Valid →
    ∃ (I : Type) (_ : _root_.Countable I) (K : _root_.SFLean.Full.Thermal.Sandwich.Hamiltonian (_root_.SFLean.Full.Contrib.CMM.Original a) I),
      _root_.SFLean.Full.Contrib.CMM.OriginalHeatLinked a K

/-- Transport of the supplied scalar FK instance to the native sector kernels. -/
def P_Contrib_CMM_SectorFKDictionaryStatement : Prop :=
  SFLean.Full.Contrib.UFK.BasisStatement → ∀ a : _root_.SFLean.Full.Contrib.CMM.Application, a.Valid →
    ∀ D : _root_.SFLean.Full.Fix2.SAND.SectorData (d := 3) a.geometry,
    _root_.SFLean.Full.Fix2.SAND.PathDirichletLinked a D.K →
    ∀ u : ℝ, 0 < u → _root_.SFLean.Full.Thermal.Sandwich.SectorHeatKernelStatement a.geometry
      D.K u (a.sector u)

end SFLean.Full.Contrib.UFK
