module

public import SFLean.Full.Entropy.Fix.TensorCutoff

@[expose] public section

namespace SFLean.Full.Entropy.Fix
noncomputable section
open scoped BigOperators Topology ComplexOrder
open Filter
variable {A B C : Type*} [Encodable A] [Encodable B] [Encodable C]

open Vendor.QuantumSSA in
/-- The actual unnormalized compressed marginals, embedded back in their original spaces. -/
def localEmbeddedV2 (s : Triple A B C) (n : ℕ) : Triple A B C where
  full := embedMatrix (finiteVector3V2 n) (localMatrixV2 s n)
  middle := embedMatrix (finiteVector1V2 n) (ptrR (ptrL (assocMatrix (localMatrixV2 s n))))
  left := embedMatrix (finiteVector2V2 n) (ptrR (localMatrixV2 s n))
  right := embedMatrix (finiteVector2V2 n) (ptrL (assocMatrix (localMatrixV2 s n)))

/-- Finite matrices and embedded operators have exactly the same nonzero eigenvalues. -/
def LocalEmbeddedSpectraStatementV2 (A B C : Type*) [Encodable A] [Encodable B]
    [Encodable C] : Prop :=
  ∀ (s : Triple A B C) (q : ℕ → Fin 4 → ℕ → ℝ), TripleDensity s →
    (∀ n k, LocalSpectrumV2 s n k (q n k)) → ∀ n,
    TripleResolution (localEmbeddedV2 s n) (fun k i => localMassV2 s n * q n k i)

/-- Slicing and positivity dominate each compressed marginal by a local contraction. -/
def LocalEmbeddedOrderStatementV2 (A B C : Type*) [Encodable A] [Encodable B]
    [Encodable C] : Prop :=
  ∀ s : Triple A B C, Compatible s → TripleDensity s → ∀ n, TripleDominated s (localEmbeddedV2 s n)

/-- The finite-rank local marginals converge in operator norm to the actual marginals. -/
def LocalEmbeddedNormLimitStatementV2 (A B C : Type*) [Encodable A] [Encodable B]
    [Encodable C] : Prop :=
  ∀ s : Triple A B C, Compatible s → TripleDensity s → ∀ k,
    Tendsto (fun n => tripleNormDistance s (localEmbeddedV2 s n) k) atTop (𝓝 0)

open Vendor.QuantumSSA in
theorem local_spectrum_existence_v2
    (hpos : LocalMatrixPositiveStatementV2 A B C)
    (hf0 : ∀ n, FiniteMatrixSpectrumStatement ((Fin (n+1) × Fin (n+1)) × Fin (n+1)))
    (hf1 : ∀ n, FiniteMatrixSpectrumStatement (Fin (n+1)))
    (hf2 : ∀ n, FiniteMatrixSpectrumStatement (Fin (n+1) × Fin (n+1))) :
    LocalSpectrumExistenceStatementV2 A B C := by
  intro n k s hd
  let M := localNormalizedV2 s n
  have hM := (hpos s hd n).1
  have htr := (hpos s hd n).2
  have hL := ptrR_posSemidef hM
  have hR := ptrL_posSemidef (reindexHom_posSemidef _ hM : (assocMatrix M).PosSemidef)
  have hB := ptrR_posSemidef hR
  have htR : (ptrL (assocMatrix M)).trace = M.trace := by
    rw [ptrL_eq_swap, trace_ptrR, reindexHom_trace]
    exact reindexHom_trace _ _
  have htB : (ptrR (ptrL (assocMatrix M))).trace = M.trace := by rw [trace_ptrR,htR]
  have htL : (ptrR M).trace = M.trace := trace_ptrR _
  fin_cases k
  · exact hf0 n M hM htr
  · exact hf1 n _ hB (by change (ptrR (ptrL (assocMatrix M))).trace.re ≤ 1; rw [htB]; exact htr)
  · exact hf2 n _ hL (by change (ptrR M).trace.re ≤ 1; rw [htL]; exact htr)
  · exact hf2 n _ hR (by change (ptrL (assocMatrix M)).trace.re ≤ 1; rw [htR]; exact htr)

theorem local_spectral_bound_v2
    (hembed : LocalEmbeddedSpectraStatementV2 A B C) (horder : LocalEmbeddedOrderStatementV2 A B C)
    (h0 : ContractionSpectrumBoundStatement (Hilbert ((A × B) × C)))
    (h1 : ContractionSpectrumBoundStatement (Hilbert B))
    (h2 : ContractionSpectrumBoundStatement (Hilbert (A × B)))
    (h3 : ContractionSpectrumBoundStatement (Hilbert (B × C))) : LocalSpectralBoundStatementV2 A B C := by
  intro s p q hc hd hp hq n k i
  rcases hp with ⟨⟨v0,hv0⟩, ⟨v1,hv1⟩, ⟨v2,hv2⟩, ⟨v3,hv3⟩⟩
  rcases hembed s q hd hq n with ⟨⟨w0,hw0⟩, ⟨w1,hw1⟩, ⟨w2,hw2⟩, ⟨w3,hw3⟩⟩
  have hdom := horder s hc hd n
  fin_cases k
  · exact h0 _ _ _ _ _ _ hv0 hw0 hdom.1 i
  · exact h1 _ _ _ _ _ _ hv1 hw1 hdom.2.1 i
  · exact h2 _ _ _ _ _ _ hv2 hw2 hdom.2.2.1 i
  · exact h3 _ _ _ _ _ _ hv3 hw3 hdom.2.2.2 i

theorem local_spectral_limit_v2
    (hembed : LocalEmbeddedSpectraStatementV2 A B C) (hnorm : LocalEmbeddedNormLimitStatementV2 A B C)
    (h0 : SpectralNormPerturbationStatement (Hilbert ((A × B) × C)))
    (h1 : SpectralNormPerturbationStatement (Hilbert B))
    (h2 : SpectralNormPerturbationStatement (Hilbert (A × B)))
    (h3 : SpectralNormPerturbationStatement (Hilbert (B × C))) : LocalSpectralLimitStatementV2 A B C := by
  intro s p q hc hd hp hq k i
  rcases hp with ⟨⟨v0,hv0⟩, ⟨v1,hv1⟩, ⟨v2,hv2⟩, ⟨v3,hv3⟩⟩
  have he := hembed s q hd hq
  fin_cases k
  · exact spectral_limit_of_norm h0 _ _ v0 (p 0) _ hv0 (fun n => (he n).1) (hnorm s hc hd 0) i
  · exact spectral_limit_of_norm h1 _ _ v1 (p 1) _ hv1 (fun n => (he n).2.1) (hnorm s hc hd 1) i
  · exact spectral_limit_of_norm h2 _ _ v2 (p 2) _ hv2 (fun n => (he n).2.2.1) (hnorm s hc hd 2) i
  · exact spectral_limit_of_norm h3 _ _ v3 (p 3) _ hv3 (fun n => (he n).2.2.2) (hnorm s hc hd 3) i

end
end SFLean.Full.Entropy.Fix
