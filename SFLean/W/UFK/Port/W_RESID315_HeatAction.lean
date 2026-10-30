module

public import SFLean.W.RESID315.HeatAction
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CRM14_HeatAction
public import SFLean.W.UFK.Port.W_RESID315_NativeAction

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.RESID315


set_option autoImplicit false
open Classical MeasureTheory Set Filter
open scoped ENNReal BigOperators

open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib CRM
open SFLean.Full.W CRM14

theorem P_W_RESID315_DistinguishedHeatActionStatement_holds :
    SFLean.Full.Contrib.UFK.P_Contrib_CRM14_DistinguishedHeatActionStatement := by
  intro hfk hb h q hp n E v hv t ht k
  let U := _root_.SFLean.Full.Contrib.CRM.coordinates (_root_.SFLean.Full.Contrib.SUPC.region q)
  have hU : _root_.SFLean.Full.Thermal.Energy.geometryValid (.container U) := hp.1
  have hr : 0 < _root_.SFLean.Full.Thermal.Energy.radius (_root_.SFLean.Full.Contrib.CRM.energyParameters q) := _root_.div_pos hp.2.2.1 hp.2.2.2.2
  obtain ⟨_, _, _, _, hw⟩ := hv
  have hu := (hw k).1
  have ha := SFLean.Full.W.UFK.P_W_RESID315_native_weak_action hfk hb h U hU (_root_.SFLean.Full.Thermal.Energy.radius (_root_.SFLean.Full.Contrib.CRM.energyParameters q)) hr
    (n+1) (v k) hu.1 (E k)
    (_root_.SFLean.Full.W.RESID315.distinguished_weak_labelled _ _ n (v k) hu (E k) (hw k).2) t ht
  filter_upwards [ha] with X hX
  exact (_root_.SFLean.Full.W.RESID315.oldKernel_action_eq_native hb U hU _ hr n t ht (v k).1
    (fun π => by simpa only [_root_.SFLean.Full.W.CRM14.oldPermute_cons, _root_.SFLean.Full.Contrib.CRM.energyParameters, U] using hu.2 π) X).trans hX

end SFLean.Full.W.UFK
