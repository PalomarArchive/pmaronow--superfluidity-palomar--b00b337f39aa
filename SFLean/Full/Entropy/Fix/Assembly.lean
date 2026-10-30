module

public import SFLean.Full.Entropy.Assembly
public import SFLean.Full.Entropy.Fix.SSA
public import SFLean.Full.Entropy.Fix.Positivity
public import SFLean.Full.Entropy.Fix.Mass
public import SFLean.Full.Entropy.Fix.FrameMatrices
public import SFLean.Full.Entropy.Fix.RelativeIdentification

@[expose] public section

namespace SFLean.Full.Entropy.Fix
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Explicit open leaves for the local tensor approximation; no theorem is stored in a model. -/
def SSAAnalyticNodesV2 (A B C : Type*) [Encodable A] [Encodable B] [Encodable C] : Prop :=
  PositiveSpectralResolutionStatement (coordinateBasis ((A × B) × C)) ∧
  PositiveSpectralResolutionStatement (coordinateBasis B) ∧
  PositiveSpectralResolutionStatement (coordinateBasis (A × B)) ∧
  PositiveSpectralResolutionStatement (coordinateBasis (B × C)) ∧
  SpectralEntropyTraceStatement (coordinateBasis ((A × B) × C)) ∧
  SpectralEntropyTraceStatement (coordinateBasis B) ∧
  SpectralEntropyTraceStatement (coordinateBasis (A × B)) ∧
  SpectralEntropyTraceStatement (coordinateBasis (B × C)) ∧
  (∀ n, FiniteMatrixSpectrumStatement ((Fin (n+1) × Fin (n+1)) × Fin (n+1))) ∧
  (∀ n, FiniteMatrixSpectrumStatement (Fin (n+1))) ∧
  (∀ n, FiniteMatrixSpectrumStatement (Fin (n+1) × Fin (n+1))) ∧
  FinitePaddedSpectrumStatementV2 ((A × B) × C) ∧
  FinitePaddedSpectrumStatementV2 B ∧ FinitePaddedSpectrumStatementV2 (A × B) ∧
  FinitePaddedSpectrumStatementV2 (B × C) ∧
  LocalEmbeddedOrderStatementV2 A B C ∧ LocalEmbeddedNormLimitStatementV2 A B C ∧
  ContractionSpectrumBoundStatement (Hilbert ((A × B) × C)) ∧
  ContractionSpectrumBoundStatement (Hilbert B) ∧
  ContractionSpectrumBoundStatement (Hilbert (A × B)) ∧
  ContractionSpectrumBoundStatement (Hilbert (B × C)) ∧
  SpectralNormPerturbationStatement (Hilbert ((A × B) × C)) ∧
  SpectralNormPerturbationStatement (Hilbert B) ∧
  SpectralNormPerturbationStatement (Hilbert (A × B)) ∧
  SpectralNormPerturbationStatement (Hilbert (B × C))

/-- Open general-Hilbert-space leaves, disclosed as an ordinary transparent conjunction. -/
def EntropyAnalyticNodesV2 (a : HilbertBasis ℕ ℂ E) : Prop :=
  PositiveSpectralResolutionStatement a ∧ SpectralEntropyTraceStatement a ∧
  SpectralEntropyReconstructionStatement a ∧ IsometryDensityStatement a a ∧
  BBStarResolutionStatement (E := E) (F := E) ∧
  ScalarRelativeIntegralStatement ∧ ResolventTestUpperStatement a ∧ ResolventFiniteTestStatement a ∧
  FiniteRankTestContinuityStatement a ∧
  (∀ n, RegularizedMixtureStatement (Fin n ⊕ Unit)) ∧
  FlaggedMatrixStateStatement a ∧ FlaggedTraceDistanceStatement a ∧
  FlaggedSpectralLiftStatement a ∧ FlaggedSpectralIdentificationStatementV2 a ∧
  PowerTraceSpectrumStatement a ∧ DiagonalPowerTraceStatement a ∧ PositiveProductTraceStatement a ∧
  MixtureEntropyUpperStatement a ∧ MixtureEntropyConcavityStatement a ∧
  PinchingPhaseAverageStatement E ∧ SectorEntropyIdentityStatement a ∧ GibbsRelativeIdentityStatement a

theorem assemble_ssa_v2 {A B C : Type*} [Encodable A] [Encodable B] [Encodable C]
    (h : SSAAnalyticNodesV2 A B C) : StrongSubadditivityStatement A B C := by
  rcases h with ⟨r0,r1,r2,r3,e0,e1,e2,e3,f0,f1,f2,he0,he1,he2,he3,ho,hn,c0,c1,c2,c3,w0,w1,w2,w3⟩
  have hpos := local_matrix_positive_v2 A B C
  have hmass := local_mass_limit_v2 A B C
  have he := local_embedded_spectra_v2 (local_frame_matrices_v2 A B C) he0 he1 he2 he3
  exact strong_subadditivity_v2 r0 r1 r2 r3 e0 e1 e2 e3 (local_spectrum_existence_v2 hpos f0 f1 f2) hpos hmass
    (local_spectral_bound_v2 he ho c0 c1 c2 c3) (local_spectral_limit_v2 he hn w0 w1 w2 w3)

/-- Complete assembly from the disclosed leaf statements. Gibbs needs no open node. -/
theorem continuum_entropy_v2 (a : HilbertBasis ℕ ℂ E) {A B C : Type*}
    [Encodable A] [Encodable B] [Encodable C]
    (hssa : SSAAnalyticNodesV2 A B C) (hunit : SSAAnalyticNodesV2 A Unit C)
    (htransport : UnitMiddleTransportStatement A C) (h : EntropyAnalyticNodesV2 a) :
    ContinuumEntropyStatement a A B C := by
  rcases h with ⟨hres,hent,hrecon,hstate,hbb,hscalar,hresupper,hresfinite,htest,hreg,
    hflag,hdistance,hspectral,hidentify,hpower,hdiagonal,hproduct,hupper,hconcave,hphase,hsector,hgibbsrel⟩
  have hidentify := flagged_relative_identification_v2 a hflag
    (fun n => matrix_relative_spectral_v2 (Fin n ⊕ Unit)) hidentify
  have hresolvent := resolvent_spectral a hresupper hresfinite
  have hlsc := relative_entropy_lower_semicontinuity a
    (relative_integral_identity a hscalar hresolvent) hresolvent (relative_integrand_lower_limit a htest)
  have hlift := flagged_lift a hdistance hspectral hidentify
  have hm := common_mixture a (fun n => finite_mixture _ (hreg n)) hflag
    (flagged_mixture_affine a) (flagged_relative_approximation a hlift hlsc)
  have hi := isometry_entropy a a hres hent hstate hrecon
  have hd := dephasing_entropy a hi hupper hconcave hphase
  exact ⟨assemble_ssa_v2 hssa, subadditivity (assemble_ssa_v2 hunit) htransport,
    finite_energy_entropy a a, gibbs_variational a a, gibbs_attainment a a,
    hm, common_mixture_limit a hlsc,
    positive_trace_holder a hpower hdiagonal scalar_sequence_holder hproduct,
    hi, bbStar_entropy a a hres hent hbb hrecon, hd, sector_entropy_bound a hd hsector,
    hgibbsrel, gibbs_relative_comparison a hgibbsrel, entropy_basis_independence a a⟩

end
end SFLean.Full.Entropy.Fix
