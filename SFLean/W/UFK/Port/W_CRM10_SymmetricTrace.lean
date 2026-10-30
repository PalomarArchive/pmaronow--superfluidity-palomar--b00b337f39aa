module

public import SFLean.W.CRM10.SymmetricTrace
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CRM_Kernel

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.CRM10


open MeasureTheory Set
open scoped ENNReal Topology BigOperators

open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.CRM

theorem P_W_CRM10_SymmetricTraceStatement_holds : SFLean.Full.Contrib.UFK.P_Contrib_CRM_SymmetricTraceStatement := by
  intro _ hb hs hfk q hp _ _ j hne
  let U : _root_.Set _root_.SFLean.Full.Thermal.Energy.Point := _root_.SFLean.Full.Contrib.CRM.coordinates (_root_.SFLean.Full.Contrib.SUPC.region q)
  have hg : _root_.SFLean.Full.Thermal.Energy.geometryValid (.container U) := hp.1
  have hr : 0 < _root_.SFLean.Full.Thermal.Energy.radius (_root_.SFLean.Full.Contrib.CRM.energyParameters q) := _root_.div_pos hp.2.2.1 hp.2.2.2.2
  rw [_root_.SFLean.Full.W.CRM10.fullTrace_eq_diagonal hb hs (_root_.SFLean.Full.Contrib.CRM.energyParameters q) U _root_.rfl hg hr hp.2.2.2.1 j]
  by_cases hj : j = 0
  · subst j
    rw [_root_.SFLean.Full.Thermal.Energy.partition_vacuum, _root_.SFLean.Full.W.CRM10.vacuum_diagonal]
  · rw [_root_.SFLean.Full.W.CRM10.partition_transport (_root_.SFLean.Full.Contrib.CRM.energyParameters q) U _root_.rfl hp.2.2.2.1 j hj]
    have hopen : _root_.IsOpen (_root_.WithLp.ofLp ⁻¹' U : _root_.Set _root_.SFLean.Full.Operators.R3) :=
      hg.1.1.preimage (_root_.PiLp.continuous_ofLp 2 _)
    have he : (_root_.WithLp.ofLp ⁻¹' U : _root_.Set _root_.SFLean.Full.Operators.R3) = _root_.WithLp.toLp 2 '' U := by
      ext x
      constructor
      · intro hx
        exact ⟨_root_.WithLp.ofLp x, hx, _root_.rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact hy
    have hbound : _root_.Bornology.IsBounded (_root_.WithLp.ofLp ⁻¹' U : _root_.Set _root_.SFLean.Full.Operators.R3) := by
      rw [he]
      let E := (_root_.PiLp.continuousLinearEquiv 2 ℝ (fun _ : _root_.Fin 3 => ℝ)).symm
      exact E.toContinuousLinearMap.lipschitzWith.isBounded_image hg.1.2.1
    exact _root_.SFLean.Full.W.CC01.CDT.diagonalTrace_of_heatKernel
      (SFLean.Full.W.UFK.containerHeatKernel_from_basis hfk) j (_root_.Nat.pos_of_ne_zero hj)
      (_root_.WithLp.ofLp ⁻¹' U) (_root_.SFLean.Full.Thermal.Energy.radius (_root_.SFLean.Full.Contrib.CRM.energyParameters q)) q.T hopen hbound hr
      (_root_.SFLean.Full.W.CRM10.containerAllowed_nonempty U _ j hg hne) 0 0

end SFLean.Full.W.UFK
