module

public import SFLean.W.CFIX02.Kernel
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CFIX_Model
public import SFLean.W.UFK.Port.W_CFIX02_Ambient

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.CFIX02


set_option autoImplicit false
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib

theorem P_W_CFIX02_ContainerKernelStatementV3_holds : SFLean.Full.Contrib.UFK.P_Contrib_CFIX_ContainerKernelStatementV3 := by
  intro _hJ hFK U hg
  have hU : _root_.IsOpen U := by
    simpa only [_root_.Set.preimage_preimage, _root_.Function.comp_def,
      _root_.ContinuousLinearEquiv.apply_symm_apply, _root_.Set.preimage_id'] using
      hg.1.1.preimage _root_.SFLean.Full.Contrib.CCAL.pointEquiv.symm.continuous
  refine ⟨_root_.SFLean.Full.Contrib.CCAL67.containerHeat U, ⟨?_, ?_⟩, _root_.SFLean.Full.W.CCAL67.containerHeat_positive U hU⟩
  · intro r W t _hr _hW _ht X Y
    exact _root_.SFLean.Full.W.CCAL67.containerHeat_vacuum U r W t X Y
  · intro r j W hr hj hW
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      exact (_root_.SFLean.Full.W.CCAL67.containerHeat_positive U hU r j W t hr hW ht).1
    · intro hn t _ht
      exact _root_.Filter.Eventually.of_forall fun X => _root_.Filter.Eventually.of_forall fun Y =>
        _root_.SFLean.Full.W.CCAL67.containerHeat_empty U r j hj hn W t X Y
    · intro hn
      obtain ⟨E, v, hmono, hlim, hv, hc, hm, he, hsum⟩ :=
        _root_.SFLean.Full.W.CCAL67.labelled_spectrum (_root_.SFLean.Full.Contrib.CCAL.pointEquiv ⁻¹' U) hg r j hj W hW hn
      refine ⟨E, v, hmono, hlim, hv, hc, hm, he, ?_⟩
      intro t ht u w
      have hk := SFLean.Full.W.UFK.P_W_CFIX02_rawKernel_ambient_pairing hFK U hU hg r j hj W hW hn t ht u w
      have hrep : (_root_.SFLean.Full.Contrib.CCAL67.containerHeat U).labelled r j W t =
          _root_.SFLean.Full.Contrib.CCAL67.rawKernel U r j W t := by
        simp only [_root_.SFLean.Full.Contrib.CCAL67.containerHeat, _root_.ite_eq_right (_root_.Nat.ne_of_gt hj), _root_.ite_eq_left hn]
      rw [hrep]
      exact ⟨_root_.SFLean.Full.W.CCAL67.rawKernel_pair_integrable U hU hg r j W hW t ht u w,
        (hsum t ht u w).summable, hk.trans (hsum t ht u w).tsum_eq.symm⟩

end SFLean.Full.W.UFK
