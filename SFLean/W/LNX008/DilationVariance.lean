module

public import SFLean.W.LNX008.Laws
public import SFLean.W.LNX008.Area

@[expose] public section

noncomputable section

namespace SFLean.Full.W.LNX008

open SFLean.Full.NCRI

theorem DilationVarianceStatement_holds : SFLean.Full.NCRI.DilationVarianceStatement := by
  intro Ω N L a T hΩ hN ha hcfg s hs n
  unfold directionalVariance
  rw [dilation_law Ω N L a T hΩ hN ha hcfg s hs]
  exact directionalVariance_scale_map N s hs _ n

end SFLean.Full.W.LNX008
