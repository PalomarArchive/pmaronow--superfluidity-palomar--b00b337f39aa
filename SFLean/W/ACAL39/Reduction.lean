module

public import SFLean.W.ACAL39.Spectrum
public import SFLean.Full.Contrib.ACAL39.SandwichIntegral

@[expose] public section

noncomputable section

namespace SFLean.Full.W.ACAL39

theorem CompanionPairingStatement_of_sandwichIntegral
    (h : SFLean.Full.Contrib.ACAL39.SandwichIntegralStatement) :
    SFLean.Full.Contrib.ACAL39.CompanionPairingStatement := by
  intro p d hγ B hB hBB hK G hG _hM τ hτ hc u v
  rw [companion_pair_integral hG hτ hc]
  rw [((h p d hγ B hB hBB hK G hG).2 u v).2]

theorem SquareRootSpectrumStatement_of_sandwichIntegral
    (h : SFLean.Full.Contrib.ACAL39.SandwichIntegralStatement) :
    SFLean.Full.Contrib.ACAL.SquareRootSpectrumStatement :=
  SquareRootSpectrumStatement_of_companionPairing
    (CompanionPairingStatement_of_sandwichIntegral h)

end SFLean.Full.W.ACAL39
