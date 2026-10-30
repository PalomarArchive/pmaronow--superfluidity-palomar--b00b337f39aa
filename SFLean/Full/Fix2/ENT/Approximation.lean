module

public import SFLean.Full.Fix2.ENT.Cutoffs
public import SFLean.Full.Fix2.ENT.FiniteSpectrum

@[expose] public section

namespace SFLean.Full.Fix2.ENT
noncomputable section
open SFLean.Full.Entropy
open scoped Topology
open Filter
variable {A B C : Type*} [Encodable A] [Encodable B] [Encodable C]

def localEmbeddedV2 (s : Triple A B C) (n : ℕ) : Triple A B C :=
  Entropy.Fix.localEmbeddedV2 s n

/-- Transport spectra through the checked coordinate inclusions, with zero slots discarded. -/
def LocalEmbeddedSpectraStatementV2 (A B C : Type*) [Encodable A] [Encodable B]
    [Encodable C] : Prop :=
  ∀ (s : Triple A B C) (q : ℕ → Fin 4 → ℕ → ℝ), TripleDensity s →
    (∀ n k, LocalSpectrumV2 s n k (q n k)) → ∀ n,
    TripleResolution (localEmbeddedV2 s n) (fun k i => localMassV2 s n * q n k i)

/-- All four checked compressions are dominated by contractions of the true marginals. -/
def LocalEmbeddedOrderStatementV2 (A B C : Type*) [Encodable A] [Encodable B]
    [Encodable C] : Prop :=
  ∀ s : Triple A B C, Compatible s → TripleDensity s → ∀ n,
    TripleDominated s (localEmbeddedV2 s n)

/-- The four checked, unnormalized compressions converge to the true marginal operators. -/
def LocalEmbeddedNormLimitStatementV2 (A B C : Type*) [Encodable A] [Encodable B]
    [Encodable C] : Prop :=
  ∀ s : Triple A B C, Compatible s → TripleDensity s → ∀ k,
    Tendsto (fun n => tripleNormDistance s (localEmbeddedV2 s n) k) atTop (𝓝 0)

/-- General finite transport; its zero-trace case is included in the conclusion. -/
def FinitePaddedSpectrumStatementV2 (X : Type*) : Prop :=
  Entropy.Fix.FinitePaddedSpectrumStatementV2 X

theorem local_embedded_spectra_v2
    (h0 : FinitePaddedSpectrumStatementV2 ((A × B) × C))
    (h1 : FinitePaddedSpectrumStatementV2 B)
    (h2 : FinitePaddedSpectrumStatementV2 (A × B))
    (h3 : FinitePaddedSpectrumStatementV2 (B × C)) : LocalEmbeddedSpectraStatementV2 A B C :=
  Entropy.Fix.local_embedded_spectra_v2 (Entropy.Fix.local_frame_matrices_v2 A B C) h0 h1 h2 h3

theorem local_spectrum_existence_v2 (A B C : Type*)
    [Encodable A] [Encodable B] [Encodable C] :
    LocalSpectrumExistenceStatementV2 A B C :=
  Entropy.Fix.local_spectrum_existence_v2 (local_matrix_positive_v2 A B C)
    (fun _ => finite_matrix_spectrum_v2 _) (fun _ => finite_matrix_spectrum_v2 _)
    (fun _ => finite_matrix_spectrum_v2 _)

theorem local_spectral_bound_v2
    (he : LocalEmbeddedSpectraStatementV2 A B C) (ho : LocalEmbeddedOrderStatementV2 A B C)
    (h0 : ContractionSpectrumBoundStatement (Hilbert ((A × B) × C)))
    (h1 : ContractionSpectrumBoundStatement (Hilbert B))
    (h2 : ContractionSpectrumBoundStatement (Hilbert (A × B)))
    (h3 : ContractionSpectrumBoundStatement (Hilbert (B × C))) :
    LocalSpectralBoundStatementV2 A B C :=
  Entropy.Fix.local_spectral_bound_v2 he ho h0 h1 h2 h3

theorem local_spectral_limit_v2
    (he : LocalEmbeddedSpectraStatementV2 A B C) (hn : LocalEmbeddedNormLimitStatementV2 A B C)
    (h0 : SpectralNormPerturbationStatement (Hilbert ((A × B) × C)))
    (h1 : SpectralNormPerturbationStatement (Hilbert B))
    (h2 : SpectralNormPerturbationStatement (Hilbert (A × B)))
    (h3 : SpectralNormPerturbationStatement (Hilbert (B × C))) :
    LocalSpectralLimitStatementV2 A B C :=
  Entropy.Fix.local_spectral_limit_v2 he hn h0 h1 h2 h3

end
end SFLean.Full.Fix2.ENT
