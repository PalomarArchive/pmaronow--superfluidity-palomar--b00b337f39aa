module

public import SFLean.W.THW045.Container
public import SFLean.W.THW045.Torus

@[expose] public section

namespace SFLean.Full.W.THW045

theorem CellEnergyStatement_holds : SFLean.Full.Thermal.Energy.CellEnergyStatement := by
  intro g hg r j I u hr hu
  cases g with
  | container U => exact container_cell_energy U I hr u hu
  | torus L =>
    obtain ⟨K, hK, hL⟩ := hg.1
    exact torus_cell_energy L hL I hr u hu

end SFLean.Full.W.THW045
