module

public import SFLean.Full.Entropy.Approximation
public import SFLean.Full.Entropy.Finite
public import SFLean.Full.Entropy.GibbsRelative
public import SFLean.Full.Entropy.Holder
public import SFLean.Full.Entropy.Mixture
public import SFLean.Full.Entropy.Sectors

@[expose] public section

namespace SFLean.Full.Entropy
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Explicit open leaves for the local tensor approximation; no theorem is stored in a model. -/
def SSAAnalyticNodes (A B C : Type*) [Encodable A] [Encodable B] [Encodable C] : Prop :=
  PositiveSpectralResolutionStatement (coordinateBasis ((A × B) × C)) ∧
  PositiveSpectralResolutionStatement (coordinateBasis B) ∧
  PositiveSpectralResolutionStatement (coordinateBasis (A × B)) ∧
  PositiveSpectralResolutionStatement (coordinateBasis (B × C)) ∧
  SpectralEntropyTraceStatement (coordinateBasis ((A × B) × C)) ∧
  SpectralEntropyTraceStatement (coordinateBasis B) ∧
  SpectralEntropyTraceStatement (coordinateBasis (A × B)) ∧
  SpectralEntropyTraceStatement (coordinateBasis (B × C)) ∧
  LocalMatrixPositiveStatement A B C ∧ LocalMassLimitStatement A B C ∧
  (∀ n, FiniteMatrixSpectrumStatement ((Fin (n+1) × Fin (n+1)) × Fin (n+1))) ∧
  (∀ n, FiniteMatrixSpectrumStatement (Fin (n+1))) ∧
  (∀ n, FiniteMatrixSpectrumStatement (Fin (n+1) × Fin (n+1))) ∧
  LocalEmbeddedSpectraStatement A B C ∧
  LocalEmbeddedOrderStatement A B C ∧ LocalEmbeddedNormLimitStatement A B C ∧
  ContractionSpectrumBoundStatement (Hilbert ((A × B) × C)) ∧
  ContractionSpectrumBoundStatement (Hilbert B) ∧
  ContractionSpectrumBoundStatement (Hilbert (A × B)) ∧
  ContractionSpectrumBoundStatement (Hilbert (B × C)) ∧
  SpectralNormPerturbationStatement (Hilbert ((A × B) × C)) ∧
  SpectralNormPerturbationStatement (Hilbert B) ∧
  SpectralNormPerturbationStatement (Hilbert (A × B)) ∧
  SpectralNormPerturbationStatement (Hilbert (B × C))

/-- Open general-Hilbert-space leaves, disclosed as an ordinary transparent conjunction. -/
def EntropyAnalyticNodes (a : HilbertBasis ℕ ℂ E) : Prop :=
  PositiveSpectralResolutionStatement a ∧ SpectralEntropyTraceStatement a ∧
  SpectralEntropyReconstructionStatement a ∧ IsometryDensityStatement a a ∧
  BBStarResolutionStatement (E := E) (F := E) ∧
  ScalarRelativeIntegralStatement ∧ ResolventTestUpperStatement a ∧ ResolventFiniteTestStatement a ∧
  FiniteRankTestContinuityStatement a ∧
  (∀ n, RegularizedMixtureStatement (Fin n ⊕ Unit)) ∧
  FlaggedMatrixStateStatement a ∧ FlaggedTraceDistanceStatement a ∧
  FlaggedSpectralLiftStatement a ∧ FlaggedRelativeIdentificationStatement a ∧
  PowerTraceSpectrumStatement a ∧ DiagonalPowerTraceStatement a ∧ PositiveProductTraceStatement a ∧
  MixtureEntropyUpperStatement a ∧ MixtureEntropyConcavityStatement a ∧
  PinchingPhaseAverageStatement E ∧ SectorEntropyIdentityStatement a ∧ GibbsRelativeIdentityStatement a

/-- Quantum inputs actually used in [BEC] energy, spatial localization, and the slab trace. -/
def ContinuumEntropyStatement (a : HilbertBasis ℕ ℂ E) (A B C : Type*) : Prop :=
  StrongSubadditivityStatement A B C ∧ SubadditivityStatement A C ∧
  FiniteEnergyEntropyStatement a a ∧ GibbsVariationalStatement a a ∧ GibbsAttainmentStatement a a ∧
  CommonMixtureStatement a ∧ CommonMixtureLimitStatement a ∧ PositiveTraceHolderStatement a ∧
  IsometryEntropyStatement a a ∧ BBStarEntropyStatement a a ∧
  DephasingEntropyStatement a ∧ SectorEntropyBoundStatement a ∧
  GibbsRelativeIdentityStatement a ∧ GibbsRelativeComparisonStatement a ∧ EntropyBasisIndependenceStatement a a

theorem assemble_ssa {A B C : Type*} [Encodable A] [Encodable B] [Encodable C]
    (h : SSAAnalyticNodes A B C) : StrongSubadditivityStatement A B C := by
  rcases h with ⟨r0,r1,r2,r3,e0,e1,e2,e3,hpos,hmass,f0,f1,f2,he,ho,hn,c0,c1,c2,c3,w0,w1,w2,w3⟩
  exact strong_subadditivity r0 r1 r2 r3 e0 e1 e2 e3 (local_spectrum_existence hpos f0 f1 f2) hpos hmass
    (local_spectral_bound he ho c0 c1 c2 c3) (local_spectral_limit he hn w0 w1 w2 w3)

/-- Complete assembly from the disclosed leaf statements. Gibbs needs no open node. -/
theorem continuum_entropy (a : HilbertBasis ℕ ℂ E) {A B C : Type*}
    [Encodable A] [Encodable B] [Encodable C]
    (hssa : SSAAnalyticNodes A B C) (hunit : SSAAnalyticNodes A Unit C)
    (htransport : UnitMiddleTransportStatement A C) (h : EntropyAnalyticNodes a) :
    ContinuumEntropyStatement a A B C := by
  rcases h with ⟨hres,hent,hrecon,hstate,hbb,hscalar,hresupper,hresfinite,htest,hreg,
    hflag,hdistance,hspectral,hidentify,hpower,hdiagonal,hproduct,hupper,hconcave,hphase,hsector,hgibbsrel⟩
  have hresolvent := resolvent_spectral a hresupper hresfinite
  have hlsc := relative_entropy_lower_semicontinuity a
    (relative_integral_identity a hscalar hresolvent) hresolvent (relative_integrand_lower_limit a htest)
  have hlift := flagged_lift a hdistance hspectral hidentify
  have hm := common_mixture a (fun n => finite_mixture _ (hreg n)) hflag
    (flagged_mixture_affine a) (flagged_relative_approximation a hlift hlsc)
  have hi := isometry_entropy a a hres hent hstate hrecon
  have hd := dephasing_entropy a hi hupper hconcave hphase
  exact ⟨assemble_ssa hssa, subadditivity (assemble_ssa hunit) htransport,
    finite_energy_entropy a a, gibbs_variational a a, gibbs_attainment a a,
    hm, common_mixture_limit a hlsc,
    positive_trace_holder a hpower hdiagonal scalar_sequence_holder hproduct,
    hi, bbStar_entropy a a hres hent hbb hrecon, hd, sector_entropy_bound a hd hsector,
    hgibbsrel, gibbs_relative_comparison a hgibbsrel, entropy_basis_independence a a⟩

end
end SFLean.Full.Entropy
