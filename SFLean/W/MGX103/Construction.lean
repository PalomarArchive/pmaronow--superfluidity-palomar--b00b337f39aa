module

public import SFLean.W.MGX103.Support
public import SFLean.W.MGX103.Multiplier

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.W.MGX103
open SFLean.Full.Magnetic

theorem N8ConstructionStatement_holds : SFLean.Full.Magnetic.N8ConstructionStatement := by
  apply selectedTransition
  intro p hp t ht
  exact bounded_pairing p t (endpoint_preserving p t)
    (measurable_multiplier p hp t) (multiplier_bound p hp t ht)

end SFLean.Full.W.MGX103
