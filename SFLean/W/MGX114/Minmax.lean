module

public import SFLean.Full.Magnetic.SpectralNodes
public import SFLean.Full.Operators.Fix.Reuse.OPW064.Minmax

@[expose] public section

set_option autoImplicit false

namespace SFLean.Full.W.MGX114

theorem N19MinmaxCharacterizationStatement_holds :
    SFLean.Full.Magnetic.N19MinmaxCharacterizationStatement := by
  intro p
  exact SFLean.Full.Operators.Fix.Reuse.OPW064.MinmaxCharacterizationStatement_holds
    (H := SFLean.Full.Magnetic.Hilbert p) (ι := SFLean.Full.Defs.Paths.Direction p.N)

end SFLean.Full.W.MGX114
