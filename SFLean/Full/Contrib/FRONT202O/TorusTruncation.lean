module

public import SFLean.Full.Contrib.FRONT08S.SmoothAction

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace SFLean.Full.Contrib.FRONT202O
open SFLean.Full.Thermal.Energy

/-- Smooth periodic one-particle jets supported in `{X | X 0 ∈ O}` lie in the
graph closure of those supported in the open native region. Such a function
vanishes off the native region but its closed support may meet the region's
boundary. -/
def TorusCoreTruncationStatement : Prop :=
  ∀ (L : OAI.HardSphere.Length) (O : Set Point),
    smoothCore (.torus L) 0 1 O true ⊆
      formDomain (.torus L) 0 1 (RESID321.nativeRegion (.torus L) O) true

end SFLean.Full.Contrib.FRONT202O
