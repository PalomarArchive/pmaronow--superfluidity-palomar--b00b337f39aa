module

public import SFLean.W.AMM24.Parseval
public import SFLean.W.AMM24.KernelBounds
public import SFLean.W.AMM24.FieldOperator
public import SFLean.W.AMM24.LoopNormalization

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal BigOperators

namespace SFLean.Full.W.AMM24

open SFLean.Full.Contrib.AMM
open SFLean.Full.Contrib.AMM24
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Thermal.Slab

theorem TiltedLoopTraceStatement_of_residuals
    (hhalf : TiltedHalfKernelStatement)
    (hconvolution : MixedHalfConvolutionStatement) :
    SFLean.Full.Contrib.AMM.TiltedLoopTraceStatement := by
  intro hFK _hTR a ha hW M hM D hD J _ K L hK G hG hL htilt
  obtain ⟨r, hr, hact⟩ := hhalf hFK a ha hW M hM D hD J K L hK G hG hL htilt
  have hβ : 0 < beta (SFLean.Full.Contrib.SUPT.native a.q) :=
    inv_pos.mpr a.q.T.property
  have htrace := rows_heat_trace a L hL
    (beta (SFLean.Full.Contrib.SUPT.native a.q) / 2) (half_pos hβ) r hact
  have htime : 2 * (beta (SFLean.Full.Contrib.SUPT.native a.q) / 2) =
      beta (SFLean.Full.Contrib.SUPT.native a.q) := by ring
  rw [htime] at htrace
  have hloop : coloredLoop a (field a) =
      ENNReal.ofReal (heatTrace L (beta (SFLean.Full.Contrib.SUPT.native a.q))) :=
    (coloredLoop_eq_diagonal a (field a)).trans
      ((hconvolution a ha (field a) hW).trans
        ((rows_norm_halfSquare a (field a)
          (beta (SFLean.Full.Contrib.SUPT.native a.q) / 2) r hr).symm.trans htrace))
  constructor
  · rw [hloop]
    exact ENNReal.ofReal_ne_top
  · have hn : 0 ≤ heatTrace L (beta (SFLean.Full.Contrib.SUPT.native a.q)) :=
      tsum_nonneg fun _ => (Real.exp_pos _).le
    rw [hloop, ENNReal.toReal_ofReal hn]

end SFLean.Full.W.AMM24
