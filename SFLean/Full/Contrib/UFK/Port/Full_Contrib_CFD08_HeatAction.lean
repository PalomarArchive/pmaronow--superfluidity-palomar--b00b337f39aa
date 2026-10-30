module

public import SFLean.Full.Contrib.CFD08.HeatAction
public import SFLean.W.UFK.Base

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.UFK
open SFLean.Full.Contrib.CFD08


set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

open SFLean.Full.Contrib SFLean.Full.Contrib.CFD
open SFLean.Full.Thermal.Energy

/-- Native bounded-field heat evolution of one weak eigenvector. The kernel is
the prescribed bridge representative, with its permutation average. -/
def P_Contrib_CFD08_WeakFieldHeatActionStatement : Prop :=
  SFLean.Full.Contrib.UFK.BasisStatement → _root_.SFLean.Full.Contrib.CFD.ContainerCoreStatement →
    ∀ q : _root_.SFLean.Full.Contrib.SUPC.Job, _root_.SFLean.Full.Thermal.Energy.parametersValid (_root_.SFLean.Full.Contrib.CFD.energy q) →
    ∀ J, 0 < J → J ≤ (_root_.SFLean.Full.Contrib.CFD.energy q).N →
    _root_.SFLean.Full.Thermal.Energy.nonzeroSector (_root_.SFLean.Full.Contrib.CFD.energy q).geometry (_root_.SFLean.Full.Thermal.Energy.radius (_root_.SFLean.Full.Contrib.CFD.energy q)) J →
    ∀ W, _root_.SFLean.Full.Thermal.Slab.boundedField (_root_.SFLean.Full.Contrib.CFD.physical (_root_.SFLean.Full.Contrib.CFD.energy q)).geometry W →
    ∀ (e : ℝ) (u : _root_.SFLean.Full.Thermal.Energy.Jet (_root_.SFLean.Full.Contrib.CFD.energy q).geometry J),
      _root_.SFLean.Full.Thermal.Energy.weakEigenvector (_root_.SFLean.Full.Contrib.CFD.energy q).geometry (_root_.SFLean.Full.Thermal.Energy.radius (_root_.SFLean.Full.Contrib.CFD.energy q)) J (_root_.SFLean.Full.Contrib.CFD.fieldOnCell W) e u →
      ∀ᵐ X ∂_root_.SFLean.Full.Thermal.Energy.configLaw (_root_.SFLean.Full.Contrib.CFD.energy q).geometry J,
        (∫ Y, ((_root_.SFLean.Full.Contrib.CFD.halfWeight (_root_.SFLean.Full.Contrib.CFD.energy q) J W X Y).toReal : ℂ) * u.1 Y
          ∂_root_.SFLean.Full.Thermal.Energy.configLaw (_root_.SFLean.Full.Contrib.CFD.energy q).geometry J) =
        (_root_.Real.exp (-e / (2 * (_root_.SFLean.Full.Contrib.CFD.energy q).T)) : ℂ) * u.1 X

end SFLean.Full.Contrib.UFK
