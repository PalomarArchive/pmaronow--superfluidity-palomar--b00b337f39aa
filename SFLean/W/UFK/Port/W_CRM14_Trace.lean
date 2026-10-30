module

public import SFLean.W.CRM14.Trace
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CRM_Kernel
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CRM14_HeatAction

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.CRM14


set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.CRM

theorem P_W_CRM14_oldRow_coefficient_of_heatAction
    (hAction : SFLean.Full.Contrib.UFK.P_Contrib_CRM14_DistinguishedHeatActionStatement)
    (hf : SFLean.Full.Contrib.UFK.P_Contrib_CRM_LabelledFKStatement) (hb : _root_.SFLean.Full.Contrib.CRM.NativeKernelBoundsStatement)
    (hfk : SFLean.Full.Contrib.UFK.BasisStatement)
    (q : _root_.SFLean.Full.Contrib.SUPC.Job) (hq : _root_.SFLean.Full.Thermal.Energy.parametersValid (_root_.SFLean.Full.Contrib.CRM.energyParameters q))
    (n : ℕ) (E : ℕ → ℝ) (v : ℕ → _root_.SFLean.Full.Thermal.Energy.Jet (_root_.SFLean.Full.Contrib.CRM.energyParameters q).geometry (n+1))
    (hv : _root_.SFLean.Full.Contrib.CRM.DistinguishedBasis (_root_.SFLean.Full.Contrib.CRM.energyParameters q) n E v) (t : ℝ) (ht : 0 < t) (k : ℕ) :
    ∀ᵐ X ∂_root_.SFLean.Full.Thermal.Energy.configLaw (_root_.SFLean.Full.Contrib.CRM.energyParameters q).geometry (n+1),
      _root_.Inner.inner ℂ (_root_.SFLean.Full.W.CRM14.oldRow hb (_root_.SFLean.Full.Contrib.CRM.coordinates (_root_.SFLean.Full.Contrib.SUPC.region q)) hq.1
        (_root_.SFLean.Full.Thermal.Energy.radius (_root_.SFLean.Full.Contrib.CRM.energyParameters q)) n t (_root_.div_pos hq.2.2.1 hq.2.2.2.2) ht X) (v k).1 =
          (_root_.Real.exp (-t * E k) : ℂ) * (v k).1 X := by
  unfold _root_.SFLean.Full.Thermal.Energy.parametersValid at hq
  filter_upwards [hAction hf hb hfk q hq n E v hv t ht k] with X hX
  rw [_root_.MeasureTheory.L2.inner_def]
  calc
    _ = ∫ Y, (_root_.SFLean.Full.W.CRM14.oldKernel (_root_.SFLean.Full.Contrib.CRM.coordinates (_root_.SFLean.Full.Contrib.SUPC.region q))
        (_root_.SFLean.Full.Thermal.Energy.radius (_root_.SFLean.Full.Contrib.CRM.energyParameters q)) n t X Y : ℂ) * (v k).1 Y
        ∂_root_.SFLean.Full.Thermal.Energy.configLaw (_root_.SFLean.Full.Contrib.CRM.energyParameters q).geometry (n+1) := by
      apply _root_.MeasureTheory.integral_congr_ae
      filter_upwards [_root_.SFLean.Full.W.CRM14.oldRow_ae hb (_root_.SFLean.Full.Contrib.CRM.coordinates (_root_.SFLean.Full.Contrib.SUPC.region q)) hq.1
        (_root_.SFLean.Full.Thermal.Energy.radius (_root_.SFLean.Full.Contrib.CRM.energyParameters q)) n t (_root_.div_pos hq.2.2.1 hq.2.2.2.2) ht X] with Y hY
      simp only [hY, _root_.RCLike.inner_apply, _root_.starRingEnd_apply]
      rw [show _root_.Star.star (_root_.SFLean.Full.W.CRM14.oldKernel (_root_.SFLean.Full.Contrib.CRM.coordinates (_root_.SFLean.Full.Contrib.SUPC.region q))
        (_root_.SFLean.Full.Thermal.Energy.radius (_root_.SFLean.Full.Contrib.CRM.energyParameters q)) n t X Y : ℂ) =
          (_root_.SFLean.Full.W.CRM14.oldKernel (_root_.SFLean.Full.Contrib.CRM.coordinates (_root_.SFLean.Full.Contrib.SUPC.region q))
            (_root_.SFLean.Full.Thermal.Energy.radius (_root_.SFLean.Full.Contrib.CRM.energyParameters q)) n t X Y : ℂ) from _root_.Complex.conj_ofReal _]
      exact _root_.mul_comm _ _
    _ = _ := hX

theorem P_W_CRM14_DistinguishedTraceStatement_of_heatAction
    (hAction : SFLean.Full.Contrib.UFK.P_Contrib_CRM14_DistinguishedHeatActionStatement) :
    SFLean.Full.Contrib.UFK.P_Contrib_CRM_DistinguishedTraceStatement := by
  intro hf hb _hconfig hfk hmin q hq n E v hv
  let U := _root_.SFLean.Full.Contrib.CRM.coordinates (_root_.SFLean.Full.Contrib.SUPC.region q)
  let p := _root_.SFLean.Full.Contrib.CRM.energyParameters q
  have hU : _root_.SFLean.Full.Thermal.Energy.geometryValid (.container U) := hq.1
  have hr : 0 < _root_.SFLean.Full.Thermal.Energy.radius p := _root_.div_pos hq.2.2.1 hq.2.2.2.2
  have hT : 0 < p.T := hq.2.2.2.1
  let t := p.T⁻¹/2
  have ht : 0 < t := _root_.half_pos (_root_.inv_pos.mpr hT)
  let S := (_root_.Submodule.span ℂ (_root_.Set.range (fun k => (v k).1))).topologicalClosure
  let : _root_.CompleteSpace S := (_root_.Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let := _root_.SFLean.Full.W.THW018.pointLaw_sigmaFinite (.container U)
  let : _root_.MeasureTheory.SigmaFinite (_root_.SFLean.Full.Thermal.Energy.configLaw (.container U) (n+1)) := by unfold _root_.SFLean.Full.Thermal.Energy.configLaw; infer_instance
  obtain ⟨e, he⟩ := _root_.SFLean.Full.Contrib.CC01.HalfTrace.carrier_basis
    S (fun k => (v k).1) hv.2.2.1 _root_.rfl
  have hS (X : _root_.SFLean.Full.Thermal.Energy.Config (n+1)) : _root_.SFLean.Full.W.CRM14.oldRow hb U hU (_root_.SFLean.Full.Thermal.Energy.radius p) n t hr ht X ∈ S := by
    have h := _root_.SFLean.Full.W.CRM14.oldRow_mem_carrier hb U hU (_root_.SFLean.Full.Thermal.Energy.radius p) n t hr ht X
    change _root_.SFLean.Full.W.CRM14.oldRow hb U hU (_root_.SFLean.Full.Thermal.Energy.radius p) n t hr ht X ∈
      _root_.closure (_root_.Prod.fst '' _root_.SFLean.Full.Thermal.Energy.distinguishedDomain p.geometry (_root_.SFLean.Full.Thermal.Energy.radius p) n) at h
    rw [← hv.2.2.2.1] at h
    exact h
  have hc (k : ℕ) : ∀ᵐ X ∂_root_.SFLean.Full.Thermal.Energy.configLaw (.container U) (n+1),
      _root_.Inner.inner ℂ (_root_.SFLean.Full.W.CRM14.oldRow hb U hU (_root_.SFLean.Full.Thermal.Energy.radius p) n t hr ht X) (e k : _root_.SFLean.Full.Thermal.Energy.Scalar p.geometry (n+1)) =
        (_root_.Real.exp (-t * E k) : ℂ) * (e k : _root_.SFLean.Full.Thermal.Energy.Scalar p.geometry (n+1)) X := by
    rw [show (e k : _root_.SFLean.Full.Thermal.Energy.Scalar p.geometry (n+1)) = (v k).1 from he k]
    exact SFLean.Full.W.UFK.P_W_CRM14_oldRow_coefficient_of_heatAction hAction hf hb hfk q hq n E v hv t ht k
  have htrace := _root_.SFLean.Full.Contrib.CC01.HalfTrace.kernelTrace (μ := _root_.SFLean.Full.Thermal.Energy.configLaw (.container U) (n+1))
    S e (fun X Y => (_root_.SFLean.Full.W.CRM14.oldKernel U (_root_.SFLean.Full.Thermal.Energy.radius p) n t X Y : ℂ))
    (fun k => (_root_.Real.exp (-t * E k) : ℂ))
    (fun X => (_root_.SFLean.Full.W.CRM14.oldKernel_memLp hb U hU (_root_.SFLean.Full.Thermal.Energy.radius p) n t hr ht X).ofReal) hS hc
  have htrace' : (∫⁻ X, _root_.ENNReal.ofReal (‖_root_.SFLean.Full.W.CRM14.oldRow hb U hU (_root_.SFLean.Full.Thermal.Energy.radius p) n t hr ht X‖ ^ 2)
      ∂_root_.SFLean.Full.Thermal.Energy.configLaw (.container U) (n+1)) =
        ∑' k, _root_.ENNReal.ofReal (‖(_root_.Real.exp (-t * E k) : ℂ)‖ ^ 2) := by
    calc
      _ = ∫⁻ X, ∫⁻ Y, _root_.ENNReal.ofReal (‖(_root_.SFLean.Full.W.CRM14.oldKernel U (_root_.SFLean.Full.Thermal.Energy.radius p) n t X Y : ℂ)‖ ^ 2)
          ∂_root_.SFLean.Full.Thermal.Energy.configLaw (.container U) (n+1) ∂_root_.SFLean.Full.Thermal.Energy.configLaw (.container U) (n+1) := by
        apply _root_.MeasureTheory.lintegral_congr
        intro X
        exact (_root_.SFLean.Full.Contrib.CC01.HalfTrace.integral_sq_norm _
          (_root_.SFLean.Full.W.CRM14.oldKernel_memLp hb U hU (_root_.SFLean.Full.Thermal.Energy.radius p) n t hr ht X).ofReal).symm
      _ = _ := htrace
  rw [_root_.SFLean.Full.W.CRM14.fixedTrace_eq_row_norm hb U hU p _root_.rfl hr hT n]
  change (∑' k, _root_.SFLean.Full.Thermal.Energy.heatWeight p.T
    (_root_.SFLean.Full.Thermal.Energy.minmaxOn (_root_.SFLean.Full.Thermal.Energy.distinguishedDomain p.geometry (_root_.SFLean.Full.Thermal.Energy.radius p) n) (_root_.SFLean.Full.Thermal.Energy.fieldEnergy (fun _ => 0)) k)) = _
  simp_rw [hmin p hq n E v hv, _root_.SFLean.Full.W.CRM14.heatWeight_half_square p.T hT]
  exact htrace'.symm

end SFLean.Full.W.UFK
