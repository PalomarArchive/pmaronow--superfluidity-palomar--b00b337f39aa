module

public import SFLean.Full.Contrib.ACAL42.TraceStatements
public import SFLean.W.RESID211.KernelPair
public import SFLean.W.RESID211.FormEnergy

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace SFLean.Full.W.RESID211
open SFLean.Full.Thermal.Energy

theorem KernelEnsembleEnergyStatement_holds :
    SFLean.Full.Contrib.ACAL42.KernelEnsembleEnergyStatement := by
  intro g _hg r j σ ρ hσ hkσ hw hd hm hkρ he
  exact ensembleKinetic_eq_of_statePair_eq hσ.1 hw
    (fun n hn => (hσ.2.2.1 n hn).1) hd
    (scalar_mass_summable hσ) hm hkσ hkρ
    (statePair_eq_of_kernel_eq hσ hw hm he)

end SFLean.Full.W.RESID211
