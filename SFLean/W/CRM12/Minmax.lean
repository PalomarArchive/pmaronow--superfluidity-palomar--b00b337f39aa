module

public import SFLean.Full.Contrib.CRM.Spectral
public import SFLean.W.ARM11.Minmax

@[expose] public section

open Set

namespace SFLean.Full.W.CRM12

open SFLean.Full.Thermal.Energy

/-- The supplied complete ordered weak basis determines every distinguished
minmax level on the same supported form domain. -/
theorem DistinguishedMinmaxStatement_holds :
    SFLean.Full.Contrib.CRM.DistinguishedMinmaxStatement := by
  intro p _ n E v hb k
  obtain ⟨hm, _, hon, hc, he⟩ := hb
  apply SFLean.Full.W.ARM11.ordered_weak_minmax
    (SFLean.Full.W.ARM11.distinguishedSubmodule p.geometry (radius p) n)
    (SFLean.Full.W.ARM11.distinguished_scalar_injective p.geometry (radius p) n)
    hon ?_ hm he k
  intro u hu
  rw [hc]
  exact subset_closure ⟨u, hu, rfl⟩

end SFLean.Full.W.CRM12
