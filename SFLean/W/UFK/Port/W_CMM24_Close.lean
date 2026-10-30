module

public import SFLean.W.CMM24.Close
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CMM_OperatorLeaves
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CMM24_HalfKernel
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CMM24_NativeHeat

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.CMM24


set_option autoImplicit false
open MeasureTheory
open scoped ENNReal BigOperators


open SFLean.Full.Contrib.CMM
open SFLean.Full.Contrib.CMM24
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Thermal.Slab

theorem P_W_CMM24_TiltedHalfKernelStatement_of_native
    (hNative : SFLean.Full.Contrib.UFK.P_Contrib_CMM24_NativeTiltedHeatActionStatement) : SFLean.Full.Contrib.UFK.P_Contrib_CMM24_TiltedHalfKernelStatement := by
  intro hFK a ha hW M hM D hD J _ K L hK G hG hL hTilt
  have ht := (_root_.SFLean.Full.W.CMM24.halfTime_pos a ha).le
  refine ⟨_root_.SFLean.Full.W.CMM24.kernelRow a ha (_root_.SFLean.Full.Contrib.CMM.field a) hW (_root_.SFLean.Full.Contrib.CMM24.halfTime a) ht,
    _root_.SFLean.Full.W.CMM24.kernelRow_linked a ha (_root_.SFLean.Full.Contrib.CMM.field a) hW (_root_.SFLean.Full.Contrib.CMM24.halfTime a) ht, ?_⟩
  intro f σ
  filter_upwards [hNative hFK a ha hW M hM D hD J K L hK G hG hL hTilt f σ]
    with X hX
  exact (_root_.SFLean.Full.W.CMM24.kernelRow_pairing_native a ha (_root_.SFLean.Full.Contrib.CMM.field a) hW (_root_.SFLean.Full.Contrib.CMM24.halfTime a) ht σ X f).trans hX.2.symm

theorem P_W_CMM24_TiltedLoopTraceStatement_of_halfKernel
    (hhalf : SFLean.Full.Contrib.UFK.P_Contrib_CMM24_TiltedHalfKernelStatement)
    (hconvolution : _root_.SFLean.Full.Contrib.CMM24.MixedHalfConvolutionStatement) :
    SFLean.Full.Contrib.UFK.P_Contrib_CMM_TiltedLoopTraceStatement := by
  intro hFK a ha hW M hM D hD J _ K L hK G hG hL htilt
  obtain ⟨r, hr, hact⟩ := hhalf hFK a ha hW M hM D hD J K L hK G hG hL htilt
  have hβ : 0 < _root_.SFLean.Full.Thermal.Slab.beta a.q :=
    _root_.inv_pos.mpr ha.2.1.2.2.2.2.2.1
  have htrace := _root_.SFLean.Full.W.CMM24.rows_heat_trace a L hL
    (_root_.SFLean.Full.Thermal.Slab.beta a.q / 2) (_root_.half_pos hβ) r hact
  have htime : 2 * (_root_.SFLean.Full.Thermal.Slab.beta a.q / 2) =
      _root_.SFLean.Full.Thermal.Slab.beta a.q := by ring
  rw [htime] at htrace
  have hloop : _root_.SFLean.Full.Contrib.CMM.coloredLoop a (_root_.SFLean.Full.Contrib.CMM.field a) =
      _root_.ENNReal.ofReal (_root_.SFLean.Full.Thermal.Sandwich.heatTrace L (_root_.SFLean.Full.Thermal.Slab.beta a.q)) :=
    (_root_.SFLean.Full.W.CMM24.coloredLoop_eq_diagonal a (_root_.SFLean.Full.Contrib.CMM.field a)).trans
      ((hconvolution a ha (_root_.SFLean.Full.Contrib.CMM.field a) hW).trans
        ((_root_.SFLean.Full.W.CMM24.rows_norm_halfSquare a (_root_.SFLean.Full.Contrib.CMM.field a)
          (_root_.SFLean.Full.Thermal.Slab.beta a.q / 2) r hr).symm.trans htrace))
  constructor
  · exact _root_.SFLean.Full.W.CMM24.coloredLoop_ne_top a ha (_root_.SFLean.Full.Contrib.CMM.field a) hW
  · have hn : 0 ≤ _root_.SFLean.Full.Thermal.Sandwich.heatTrace L (_root_.SFLean.Full.Thermal.Slab.beta a.q) :=
      _root_.tsum_nonneg fun _ => (_root_.Real.exp_pos _).le
    rw [hloop, _root_.ENNReal.toReal_ofReal hn]

theorem P_W_CMM24_TiltedLoopTraceStatement_of_residuals
    (hNative : SFLean.Full.Contrib.UFK.P_Contrib_CMM24_NativeTiltedHeatActionStatement)
    (hconvolution : _root_.SFLean.Full.Contrib.CMM24.MixedHalfConvolutionStatement) :
    SFLean.Full.Contrib.UFK.P_Contrib_CMM_TiltedLoopTraceStatement :=
  SFLean.Full.W.UFK.P_W_CMM24_TiltedLoopTraceStatement_of_halfKernel
    (SFLean.Full.W.UFK.P_W_CMM24_TiltedHalfKernelStatement_of_native hNative) hconvolution

end SFLean.Full.W.UFK
