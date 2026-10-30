module

public import SFLean.W.RESID21.Pairing
public import SFLean.Full.Contrib.RESID21.NativeHeat

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace SFLean.Full.W.RESID21

open SFLean.Full.Contrib.AMM SFLean.Full.Contrib.AMM24
open SFLean.Full.Contrib.RESID21

theorem halfTime_pos (a : Application) : 0 < halfTime a := by
  change 0 < a.q.T.val⁻¹ / 2
  have := a.q.T.property
  positivity

theorem TiltedHalfKernelStatement_of_residuals
    (hNative : NativeTiltedHeatActionStatement) :
    SFLean.Full.Contrib.AMM24.TiltedHalfKernelStatement := by
  intro hFK a ha hfield M hM D hD J _ K L hK G hG hL hTilt
  have ht := (halfTime_pos a).le
  refine ⟨kernelRow a ha (field a) hfield (halfTime a) ht,
    kernelRow_linked a ha (field a) hfield (halfTime a) ht, ?_⟩
  intro f σ
  filter_upwards [hNative hFK a ha hfield M hM D hD J K L hK G hG hL hTilt f σ]
    with X hX
  exact (kernelRow_pairing_native a ha (field a) hfield (halfTime a) ht σ X f).trans hX.symm

end SFLean.Full.W.RESID21
