module

public import SFLean.W.CMM24.Parseval
public import SFLean.W.CMM24.KernelBounds
public import SFLean.W.CMM24.FieldOperator
public import SFLean.W.CMM24.LoopNormalization
public import SFLean.W.CMM24.Pairing
public import SFLean.W.CMM24.Finite
public import SFLean.W.CMM24.LoopFinite
public import SFLean.Full.Contrib.CMM24.NativeHeat

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal BigOperators

namespace SFLean.Full.W.CMM24

open SFLean.Full.Contrib.CMM
open SFLean.Full.Contrib.CMM24
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Thermal.Slab

theorem halfTime_pos (a : Application) (ha : a.Valid) : 0 < halfTime a := by
  have hT : 0 < a.q.T := ha.2.1.2.2.2.2.2.1
  exact half_pos (inv_pos.mpr hT)

theorem TiltedHalfKernelStatement_of_native
    (hNative : NativeTiltedHeatActionStatement) : TiltedHalfKernelStatement := by
  intro hFK a ha hW M hM D hD J _ K L hK G hG hL hTilt
  have ht := (halfTime_pos a ha).le
  refine ⟨kernelRow a ha (field a) hW (halfTime a) ht,
    kernelRow_linked a ha (field a) hW (halfTime a) ht, ?_⟩
  intro f σ
  filter_upwards [hNative hFK a ha hW M hM D hD J K L hK G hG hL hTilt f σ]
    with X hX
  exact (kernelRow_pairing_native a ha (field a) hW (halfTime a) ht σ X f).trans hX.2.symm

theorem TiltedLoopTraceStatement_of_halfKernel
    (hhalf : TiltedHalfKernelStatement)
    (hconvolution : MixedHalfConvolutionStatement) :
    SFLean.Full.Contrib.CMM.TiltedLoopTraceStatement := by
  intro hFK a ha hW M hM D hD J _ K L hK G hG hL htilt
  obtain ⟨r, hr, hact⟩ := hhalf hFK a ha hW M hM D hD J K L hK G hG hL htilt
  have hβ : 0 < beta a.q :=
    inv_pos.mpr ha.2.1.2.2.2.2.2.1
  have htrace := rows_heat_trace a L hL
    (beta a.q / 2) (half_pos hβ) r hact
  have htime : 2 * (beta a.q / 2) =
      beta a.q := by ring
  rw [htime] at htrace
  have hloop : coloredLoop a (field a) =
      ENNReal.ofReal (heatTrace L (beta a.q)) :=
    (coloredLoop_eq_diagonal a (field a)).trans
      ((hconvolution a ha (field a) hW).trans
        ((rows_norm_halfSquare a (field a)
          (beta a.q / 2) r hr).symm.trans htrace))
  constructor
  · exact coloredLoop_ne_top a ha (field a) hW
  · have hn : 0 ≤ heatTrace L (beta a.q) :=
      tsum_nonneg fun _ => (Real.exp_pos _).le
    rw [hloop, ENNReal.toReal_ofReal hn]

theorem TiltedLoopTraceStatement_of_residuals
    (hNative : NativeTiltedHeatActionStatement)
    (hconvolution : MixedHalfConvolutionStatement) :
    SFLean.Full.Contrib.CMM.TiltedLoopTraceStatement :=
  TiltedLoopTraceStatement_of_halfKernel
    (TiltedHalfKernelStatement_of_native hNative) hconvolution

end SFLean.Full.W.CMM24
