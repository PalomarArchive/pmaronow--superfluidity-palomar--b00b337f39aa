module

public import SFLean.Full.Contrib.HFKA02.Nodes
public import SFLean.W.HFKA06.EnergyLimit

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace SFLean.Full.W.UFK

theorem AbstractHeatEnergyStatement_holds : Contrib.HFKA02.AbstractHeatEnergyStatement := by
  intro E _ _ _ F _ _ _ A hi hA hd u
  have he := HFKA06.regularHeat_energy_criterion_all A hA hd (A u)
  have hb := he.mpr ⟨u, rfl⟩
  have hl := HFKA06.regularHeat_energy_limit_all A hA hd hi u
  constructor
  · obtain ⟨C, hC, hCt⟩ := hb
    refine ⟨C, hC, ?_⟩
    intro t ht ht1
    simpa only [OAI.HardSphere.regularHeat_pos _ ht, CC01.CFK.abstractHeat] using hCt t ht ht1
  · apply hl.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [OAI.HardSphere.regularHeat_pos _ ht]
    rfl

end SFLean.Full.W.UFK
