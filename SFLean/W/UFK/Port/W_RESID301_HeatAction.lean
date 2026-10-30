module

public import SFLean.W.RESID301.HeatAction
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CFD_Dict
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CFD08_HeatAction
public import SFLean.W.UFK.Port.W_CFD08_FieldRows
public import SFLean.W.UFK.Port.W_CFD23_Kernel

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.RESID301


set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

open Contrib Contrib.CFD Contrib.RESID301 Thermal.Energy

theorem P_W_RESID301_WeakFieldHeatActionStatement_of_residual
    (htransport : _root_.SFLean.Full.Contrib.RESID301.NativeFieldFormTransportStatement) :
    SFLean.Full.Contrib.UFK.P_Contrib_CFD08_WeakFieldHeatActionStatement := by
  intro hFK hCore q hp J hJ hJN hn W hW e u hu
  obtain ⟨M, hM, hsource⟩ := SFLean.Full.W.UFK.P_W_CFD23_coordinateKernel_energy hFK q hp
    (_root_.SFLean.Full.Thermal.Energy.radius (_root_.SFLean.Full.Contrib.CFD.energy q)) J (_root_.SFLean.Full.Contrib.CFD.fieldOnCell W) (_root_.SFLean.Full.W.CFD08.fieldOnCell_bounded _ W hW)
  obtain ⟨P, hP, hrep⟩ := htransport hCore q hp J hJ hJN hn W hW M hM hsource
  let f : _root_.SFLean.Full.Contrib.RESID301.nativeSpace q J := ⟨u.1, _root_.SFLean.Full.W.RESID301.eigenvector_mem_nativeSpace q J u hu.1⟩
  let t : _root_.SFLean.Full.Defs.Paths.Duration :=
    ⟨(_root_.SFLean.Full.Contrib.CFD.energy q).T⁻¹/2, _root_.div_pos (_root_.inv_pos.mpr hp.2.2.2.1) (by norm_num)⟩
  have he : -t.val*e = -e / (2 * (_root_.SFLean.Full.Contrib.CFD.energy q).T) := by
    dsimp only [t]
    simp only [_root_.div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  have hs : (P t.val f).val = (_root_.Real.exp (-e / (2 * (_root_.SFLean.Full.Contrib.CFD.energy q).T)) : ℂ) • u.1 := by
    simpa only [he] using _root_.SFLean.Full.W.RESID301.native_family_weakEigenvector q J W
      (_root_.SFLean.Full.W.CFD08.fieldOnCell_bounded _ W hW) P M hP e u hu f _root_.rfl t.val t.property.le
  have hr := hrep t f
  rw [hs] at hr
  filter_upwards [hr, _root_.MeasureTheory.Lp.coeFn_smul (_root_.Real.exp (-e / (2 * (_root_.SFLean.Full.Contrib.CFD.energy q).T)) : ℂ) u.1]
    with X hX hc
  calc
    (∫ Y, ((_root_.SFLean.Full.Contrib.CFD.halfWeight (_root_.SFLean.Full.Contrib.CFD.energy q) J W X Y).toReal : ℂ) * u.1 Y
      ∂_root_.SFLean.Full.Thermal.Energy.configLaw (_root_.SFLean.Full.Contrib.CFD.energy q).geometry J) =
        ∫ Y, _root_.SFLean.Full.Contrib.RESID301.averagedCoordinateKernel q J W t X Y * f.val Y
          ∂_root_.SFLean.Full.Thermal.Energy.configLaw (_root_.SFLean.Full.Contrib.CFD.energy q).geometry J := by
      apply _root_.MeasureTheory.integral_congr_ae
      exact _root_.MeasureTheory.ae_of_all _ fun Y => _root_.congrArg (fun z : ℂ => z * u.1 Y)
        (_root_.SFLean.Full.W.RESID301.halfWeight_eq_coordinate q hp J W hW X Y)
    _ = ((_root_.Real.exp (-e / (2 * (_root_.SFLean.Full.Contrib.CFD.energy q).T)) : ℂ) • u.1) X := hX.2.symm
    _ = (_root_.Real.exp (-e / (2 * (_root_.SFLean.Full.Contrib.CFD.energy q).T)) : ℂ) * u.1 X := hc

theorem P_W_RESID301_FieldRowsStatement_of_residual
    (htransport : _root_.SFLean.Full.Contrib.RESID301.NativeFieldFormTransportStatement) :
    SFLean.Full.Contrib.UFK.P_Contrib_CFD_FieldRowsStatement :=
  SFLean.Full.W.UFK.P_W_CFD08_FieldRowsStatement_of_residual (SFLean.Full.W.UFK.P_W_RESID301_WeakFieldHeatActionStatement_of_residual htransport)

end SFLean.Full.W.UFK
