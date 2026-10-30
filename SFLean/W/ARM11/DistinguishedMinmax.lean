module

public import SFLean.W.ARM11.Minmax

@[expose] public section

noncomputable section
open Set
open scoped Topology

namespace SFLean.Full.W.ARM11

open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.ARM

theorem DistinguishedMinmaxStatement_holds :
    SFLean.Full.Contrib.ARM.DistinguishedMinmaxStatement := by
  intro q _ n E v hv k
  obtain ⟨hE, _, hon, hc, he⟩ := hv
  apply ordered_weak_minmax
    (distinguishedSubmodule (energyParameters q).geometry (radius (energyParameters q)) n)
    (distinguished_scalar_injective _ _ _) hon ?_ hE he k
  intro u hu
  rw [hc]
  exact subset_closure ⟨u, hu, rfl⟩

end SFLean.Full.W.ARM11
