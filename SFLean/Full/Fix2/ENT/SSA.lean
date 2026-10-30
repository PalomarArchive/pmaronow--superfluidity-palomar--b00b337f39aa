module

public import SFLean.Full.Fix2.ENT.Approximation
public import SFLean.Full.Entropy.Fix.SSA

@[expose] public section

namespace SFLean.Full.Fix2.ENT
noncomputable section
open SFLean.Full.Entropy
variable {A B C : Type*} [Encodable A] [Encodable B] [Encodable C]

def StrongSubadditivityStatementV2 (A B C : Type*) : Prop :=
  StrongSubadditivityStatement A B C

/-- Continuum SSA assembled using only the checked local cutoffs. -/
theorem strong_subadditivity_v2
    (hres0 : PositiveSpectralResolutionStatement (coordinateBasis ((A × B) × C)))
    (hres1 : PositiveSpectralResolutionStatement (coordinateBasis B))
    (hres2 : PositiveSpectralResolutionStatement (coordinateBasis (A × B)))
    (hres3 : PositiveSpectralResolutionStatement (coordinateBasis (B × C)))
    (hent0 : SpectralEntropyTraceStatement (coordinateBasis ((A × B) × C)))
    (hent1 : SpectralEntropyTraceStatement (coordinateBasis B))
    (hent2 : SpectralEntropyTraceStatement (coordinateBasis (A × B)))
    (hent3 : SpectralEntropyTraceStatement (coordinateBasis (B × C)))
    (hbound : LocalSpectralBoundStatementV2 A B C)
    (hlim : LocalSpectralLimitStatementV2 A B C) : StrongSubadditivityStatementV2 A B C :=
  Entropy.Fix.strong_subadditivity_v2 hres0 hres1 hres2 hres3 hent0 hent1 hent2 hent3
    (local_spectrum_existence_v2 A B C) (local_matrix_positive_v2 A B C)
    (local_mass_limit_v2 A B C) hbound hlim

end
end SFLean.Full.Fix2.ENT
