module

public import SFLean.W.CFD08.FieldRows
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CFD_Dict
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CFD08_HeatAction

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.CFD08


set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

open SFLean.Full.Contrib SFLean.Full.Contrib.CFD
open SFLean.Full.Thermal.Energy

theorem P_W_CFD08_FieldRowsStatement_of_residual
    (hAction : SFLean.Full.Contrib.UFK.P_Contrib_CFD08_WeakFieldHeatActionStatement) :
    SFLean.Full.Contrib.UFK.P_Contrib_CFD_FieldRowsStatement := by
  intro hFK hCore q hp d hd _hheat J hJ hJN hne W hW
  have he := (hd J hJ hne (_root_.SFLean.Full.Contrib.CFD.fieldOnCell W) (_root_.SFLean.Full.W.CFD08.fieldOnCell_bounded _ W hW)).2.1
  have hc (k : ℕ) : ∀ᵐ X ∂_root_.SFLean.Full.Thermal.Energy.configLaw (_root_.SFLean.Full.Contrib.CFD.energy q).geometry J,
      (∫ Y, _root_.SFLean.Full.W.CFD08.rawRow q J W X Y * (d.eigenjet J (_root_.SFLean.Full.Contrib.CFD.fieldOnCell W) k).1 Y
        ∂_root_.SFLean.Full.Thermal.Energy.configLaw (_root_.SFLean.Full.Contrib.CFD.energy q).geometry J) =
      (_root_.Real.exp (-(_root_.SFLean.Full.Thermal.Energy.spectralLevel (_root_.SFLean.Full.Contrib.CFD.energy q).geometry (_root_.SFLean.Full.Thermal.Energy.radius (_root_.SFLean.Full.Contrib.CFD.energy q)) J
        (_root_.SFLean.Full.Contrib.CFD.fieldOnCell W) k).toReal / (2 * (_root_.SFLean.Full.Contrib.CFD.energy q).T)) : ℂ) *
          (d.eigenjet J (_root_.SFLean.Full.Contrib.CFD.fieldOnCell W) k).1 X :=
    hAction hFK hCore q hp J hJ hJN hne W hW _ _ (he k)
  refine ⟨_root_.SFLean.Full.W.CFD08.heatRow q hp J W hW, _root_.SFLean.Full.W.CFD08.heatRow_represents q hp J W hW, ?_⟩
  filter_upwards [_root_.MeasureTheory.ae_all_iff.mpr hc] with X hX
  exact ⟨_root_.SFLean.Full.W.CFD08.heatRow_mem_carrier q hp J W hW X, fun k =>
    (_root_.SFLean.Full.W.CFD08.heatRow_inner q hp J W hW X (d.eigenjet J (_root_.SFLean.Full.Contrib.CFD.fieldOnCell W) k).1).trans (hX k)⟩

end SFLean.Full.W.UFK
