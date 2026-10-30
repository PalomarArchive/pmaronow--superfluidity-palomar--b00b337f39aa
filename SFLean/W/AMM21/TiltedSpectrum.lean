module

public import SFLean.Full.Contrib.AMM.OperatorLeaves
public import SFLean.W.AMM21.Perturbation

@[expose] public section

namespace SFLean.Full.W.AMM21

theorem TiltedSpectrumStatement_holds : SFLean.Full.Contrib.AMM.TiltedSpectrumStatement := by
  intro a _ M _ D _ J _ K _ G _
  exact boundedPerturbationSpectrum K M.A G
    (SFLean.Full.Thermal.Slab.delta (SFLean.Full.Contrib.SUPT.native a.q))

end SFLean.Full.W.AMM21
