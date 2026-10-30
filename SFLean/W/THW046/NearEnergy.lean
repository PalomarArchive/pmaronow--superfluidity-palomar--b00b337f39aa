module

public import SFLean.W.THW046.TorusEnergy
public import SFLean.W.THW046.ContainerEnergy

@[expose] public section

namespace SFLean.Full.W.THW046

theorem NearEnergyStatement_holds : SFLean.Full.Thermal.Energy.NearEnergyStatement := by
  intro g hg r s j I u hr hrs hs hu
  cases g with
  | torus L => exact nearEnergy_torus hg I u hr hrs hs hu
  | container U => exact nearEnergy_container hg.1.2.1 I u hr hrs hu

end SFLean.Full.W.THW046
