module

public import SFLean.Full.Contrib.DEDUP.Fourier
public import SFLean.W.ARM20.LowModes

@[expose] public section

namespace SFLean.Full.W.DEDUP08

/-- The positive-period construction also counts modes for an enclosing cube. -/
theorem LowModesStatement_holds : SFLean.Full.Contrib.DEDUP.LowModesStatement := by
  refine ⟨1 / 4096, by norm_num, ?_⟩
  intro l hl
  let L : SFLean.Full.Defs.Paths.Length := ⟨l, hl⟩
  refine ⟨SFLean.Full.W.ARM20.lowModes L, ?_, ?_⟩
  · obtain ⟨s, _, hs, hm⟩ := SFLean.Full.W.ARM20.lowModes_lattice L
    change s = l at hs
    simpa only [SFLean.Full.Contrib.DEDUP.LatticeAt, hs] using hm
  · exact SFLean.Full.W.ARM20.lowModes_card_lower L

end SFLean.Full.W.DEDUP08
