module

public import SFLean.W.DEDUP202.NativeHeat

@[expose] public section

namespace SFLean.Full.W.DEDUP202

theorem OriginalSpectrumStatement_holds :
    SFLean.Full.Contrib.AMM.OriginalSpectrumStatement := by
  intro _ a ha
  exact ⟨ℕ, inferInstance, originalHamiltonian a ha, originalHeatLinked a ha⟩

end SFLean.Full.W.DEDUP202
