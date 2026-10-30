module

public import SFLean.Full.Magnetic.SpectralNodes
public import SFLean.Full.Operators.Easy

@[expose] public section

namespace SFLean.Full.W.MGX110

theorem N19CompactResolutionStatement_holds :
    SFLean.Full.Magnetic.N19CompactResolutionStatement := by
  intro p
  exact SFLean.Full.Operators.compactResolution (H := SFLean.Full.Magnetic.Hilbert p)

end SFLean.Full.W.MGX110
