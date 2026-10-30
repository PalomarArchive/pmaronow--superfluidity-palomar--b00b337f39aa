module

public import SFLean.Full.Contrib.CMM.OperatorLeaves
public import SFLean.W.AMM21.Perturbation

@[expose] public section

namespace SFLean.Full.W.CMM21

theorem TiltedSpectrumStatement_holds :
    SFLean.Full.Contrib.CMM.TiltedSpectrumStatement := by
  intro a _ M _ D _ J _ K _ G _
  exact SFLean.Full.W.AMM21.boundedPerturbationSpectrum K M.A G
    (SFLean.Full.Thermal.Slab.delta a.q)

end SFLean.Full.W.CMM21
