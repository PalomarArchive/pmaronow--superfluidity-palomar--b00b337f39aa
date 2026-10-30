module

public import SFLean.Full.Fix2.ENT.SSA
public import SFLean.Full.Fix2.ENT.SpectralTransport
public import SFLean.Full.Entropy.Fix.Assembly

@[expose] public section

namespace SFLean.Full.Fix2.ENT
noncomputable section
open SFLean.Full.Entropy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The mass and positivity leaves are discharged; each remaining input is explicit. -/
def SSAAnalyticNodesV2 (A B C : Type*) [Encodable A] [Encodable B] [Encodable C] : Prop :=
  PositiveSpectralResolutionStatement (coordinateBasis ((A × B) × C)) ∧
  PositiveSpectralResolutionStatement (coordinateBasis B) ∧
  PositiveSpectralResolutionStatement (coordinateBasis (A × B)) ∧
  PositiveSpectralResolutionStatement (coordinateBasis (B × C)) ∧
  SpectralEntropyTraceStatement (coordinateBasis ((A × B) × C)) ∧
  SpectralEntropyTraceStatement (coordinateBasis B) ∧
  SpectralEntropyTraceStatement (coordinateBasis (A × B)) ∧
  SpectralEntropyTraceStatement (coordinateBasis (B × C)) ∧
  PositivePaddedSpectrumStatementV2 ((A × B) × C) ∧
  PositivePaddedSpectrumStatementV2 B ∧
  PositivePaddedSpectrumStatementV2 (A × B) ∧
  PositivePaddedSpectrumStatementV2 (B × C) ∧
  LocalEmbeddedOrderStatementV2 A B C ∧ LocalEmbeddedNormLimitStatementV2 A B C ∧
  ContractionSpectrumBoundStatement (Hilbert ((A × B) × C)) ∧
  ContractionSpectrumBoundStatement (Hilbert B) ∧
  ContractionSpectrumBoundStatement (Hilbert (A × B)) ∧
  ContractionSpectrumBoundStatement (Hilbert (B × C)) ∧
  SpectralNormPerturbationStatement (Hilbert ((A × B) × C)) ∧
  SpectralNormPerturbationStatement (Hilbert B) ∧
  SpectralNormPerturbationStatement (Hilbert (A × B)) ∧
  SpectralNormPerturbationStatement (Hilbert (B × C))

theorem assemble_ssa_v2 {A B C : Type*} [Encodable A] [Encodable B] [Encodable C]
    (h : SSAAnalyticNodesV2 A B C) : StrongSubadditivityStatementV2 A B C := by
  rcases h with ⟨r0,r1,r2,r3,e0,e1,e2,e3,t0,t1,t2,t3,ho,hn,c0,c1,c2,c3,w0,w1,w2,w3⟩
  have he := local_embedded_spectra_from_positive_v2 t0 t1 t2 t3
  exact strong_subadditivity_v2 r0 r1 r2 r3 e0 e1 e2 e3
    (local_spectral_bound_v2 he ho c0 c1 c2 c3) (local_spectral_limit_v2 he hn w0 w1 w2 w3)

theorem subadditivity_v2 {A C : Type*} [Encodable A] [Encodable C]
    (hunit : SSAAnalyticNodesV2 A Unit C) (htransport : UnitMiddleTransportStatement A C) :
    SubadditivityStatement A C := subadditivity (assemble_ssa_v2 hunit) htransport

def ContinuumEntropyStatementV2 (a : HilbertBasis ℕ ℂ E) (A B C : Type*) : Prop :=
  ContinuumEntropyStatement a A B C

/-- The package target with the four corrected local nodes propagated to both uses of SSA. -/
theorem continuum_entropy_v2 (a : HilbertBasis ℕ ℂ E) {A B C : Type*}
    [Encodable A] [Encodable B] [Encodable C]
    (hssa : SSAAnalyticNodesV2 A B C) (hunit : SSAAnalyticNodesV2 A Unit C)
    (htransport : UnitMiddleTransportStatement A C) (h : Entropy.Fix.EntropyAnalyticNodesV2 a) :
    ContinuumEntropyStatementV2 a A B C := by
  rcases h with ⟨hres,hent,hrecon,hstate,hbb,hscalar,hresupper,hresfinite,htest,hreg,
    hflag,hdistance,hspectral,hidentify,hpower,hdiagonal,hproduct,hupper,hconcave,hphase,hsector,hgibbsrel⟩
  have hidentify := Entropy.Fix.flagged_relative_identification_v2 a hflag
    (fun n => Entropy.Fix.matrix_relative_spectral_v2 (Fin n ⊕ Unit)) hidentify
  have hresolvent := resolvent_spectral a hresupper hresfinite
  have hlsc := relative_entropy_lower_semicontinuity a
    (relative_integral_identity a hscalar hresolvent) hresolvent (relative_integrand_lower_limit a htest)
  have hlift := flagged_lift a hdistance hspectral hidentify
  have hm := common_mixture a (fun n => finite_mixture _ (hreg n)) hflag
    (flagged_mixture_affine a) (flagged_relative_approximation a hlift hlsc)
  have hi := isometry_entropy a a hres hent hstate hrecon
  have hd := dephasing_entropy a hi hupper hconcave hphase
  exact ⟨assemble_ssa_v2 hssa, subadditivity_v2 hunit htransport,
    finite_energy_entropy a a, gibbs_variational a a, gibbs_attainment a a,
    hm, common_mixture_limit a hlsc,
    positive_trace_holder a hpower hdiagonal scalar_sequence_holder hproduct,
    hi, bbStar_entropy a a hres hent hbb hrecon, hd, sector_entropy_bound a hd hsector,
    hgibbsrel, gibbs_relative_comparison a hgibbsrel, entropy_basis_independence a a⟩

end
end SFLean.Full.Fix2.ENT
