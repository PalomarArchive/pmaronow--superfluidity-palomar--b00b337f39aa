module

public import SFLean.W.RESID415S.NativeEuler
public import SFLean.W.RESID415S.KernelOrder
public import SFLean.W.RESID4.KernelSeries

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.RESID415S
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.RESID415S
open SFLean.Full.Contrib.RESID330

/-- The original spectral order leaf follows from the native elliptic maximum
principle. All spectral and product-law passages are proved. -/
theorem SpectralKernelOrderStatement_of_maximum (hmax : NativeWeakMaximumStatement) :
    SFLean.Full.Contrib.RESID4.SpectralKernelOrderStatement := by
  intro _hfk g hg r j W hr hj hW a v hf t ht hs
  let := THW079.configLaw_sigmaFinite g j
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  apply kernel_nonnegative_of_pairings
    (RESID330.spectralHeatKernel_measurable a v t)
    (RESID4.spectralHeatKernel_memLp a v hf.2.2.1 t hs)
  intro u w hu hw
  rw [(RESID330.spectralHeatKernel_pairing a v hf.2.2.1 t hs u w).2]
  exact heat_pairing_nonnegative_of_maximum hmax hg hr hj hW hf ht u w hu hw

end SFLean.Full.W.RESID415S
