module

public import SFLean.Full.Magnetic.SpectralNodes
public import SFLean.Full.Operators.Fix.Reuse.OPW063.ResolventEigenfamily

@[expose] public section

namespace SFLean.Full.W.MGX113

/-- Instantiate the weak-resolvent lifting theorem on each magnetic carrier. -/
theorem N19ResolventEigenfamilyStatement_holds :
    SFLean.Full.Magnetic.N19ResolventEigenfamilyStatement := by
  intro p
  exact SFLean.Full.Operators.Fix.Reuse.OPW063.ResolventToFormEigenfamilyStatement_holds
    (H := SFLean.Full.Magnetic.Hilbert p) (ι := SFLean.Full.Defs.Paths.Direction p.N)

end SFLean.Full.W.MGX113
