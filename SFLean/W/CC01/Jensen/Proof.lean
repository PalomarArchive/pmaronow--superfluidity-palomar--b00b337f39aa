module

public import SFLean.W.CC01.Jensen.Spectral
public import SFLean.Full.Normal.InsertionAssembly
public import SFLean.W.NIX011.DistinguishedClosedForm
public import SFLean.W.NIX012.DistinguishedCompact
public import SFLean.W.NIX013.DistinguishedCarrier
public import SFLean.W.NIX014.FreeHeat
public import SFLean.W.NIX022.MinmaxBridge
public import SFLean.W.OPW035.GaussianLatticeHeat

@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped BigOperators
open SFLean.Full.Operators SFLean.Full.Normal

namespace SFLean.Full.W.CC01.Jensen

theorem distinguished_spectrum : DistinguishedSpectrumStatement :=
  SFLean.Full.Normal.distinguished_spectrum
    SFLean.Full.W.NIX011.DistinguishedClosedFormStatement_holds
    SFLean.Full.W.NIX012.DistinguishedCompactStatement_holds
    SFLean.Full.W.NIX013.DistinguishedCarrierStatement_holds
    SFLean.Full.W.NIX022.DistinguishedMinmaxBridgeStatement_holds
    SFLean.Full.W.NIX014.DistinguishedFreeHeatStatement_holds
    SFLean.Full.W.OPW035.GaussianLatticeHeatStatement_holds

end SFLean.Full.W.CC01.Jensen

namespace SFLean.Full.W.CC01

theorem SpectralJensenStatement_holds : SFLean.Full.Normal.SpectralJensenStatement := by
  intro n L a β ha hβ hne u hu hunit
  have hclosed := SFLean.Full.W.NIX011.DistinguishedClosedFormStatement_holds n L a
  have hspectrum := Jensen.distinguished_spectrum n L a ha hne
  exact Jensen.spectral_jensen (distinguishedDomain n L a) kinetic kineticPair
    hclosed.1.2.1 hclosed.2
    (fun v _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    hspectrum.1 β hβ.le (hspectrum.2 β hβ).2 u hu hunit

end SFLean.Full.W.CC01
