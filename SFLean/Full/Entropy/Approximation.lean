module

public import SFLean.Full.Entropy.SSA

@[expose] public section

namespace SFLean.Full.Entropy
noncomputable section
open scoped BigOperators Topology ComplexOrder
open Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A positive operator obtained below a contraction of another positive operator. -/
def ContractionDominated (T S : E →L[ℂ] E) : Prop :=
  ∃ V : E →L[ℂ] E, ‖V‖ ≤ 1 ∧ S ≤ V * T * V.adjoint

/-- The min–max comparison used for all four local marginals. -/
def ContractionSpectrumBoundStatement (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] : Prop :=
  ∀ (T S : E →L[ℂ] E) (v w : ℕ → E) (p q : ℕ → ℝ),
    SpectralResolution T v p → SpectralResolution S w q → ContractionDominated T S →
      ∀ i, q i ≤ p i

/-- Ordered positive eigenvalues are Lipschitz in the operator norm. -/
def SpectralNormPerturbationStatement (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] : Prop :=
  ∀ (T S : E →L[ℂ] E) (v w : ℕ → E) (p q : ℕ → ℝ),
    SpectralResolution T v p → SpectralResolution S w q → ∀ i, |q i - p i| ≤ ‖S-T‖

variable {A B C : Type*} [Encodable A] [Encodable B] [Encodable C]

def finiteVector1 {A : Type*} [Encodable A] (n : ℕ) (i : Fin (n+1)) : Hilbert A :=
  match Encodable.decode (α := A) i.val with
  | some a => coordinateBasis _ a
  | none => 0

def finiteVector2 {A B : Type*} [Encodable A] [Encodable B] (n : ℕ)
    (i : Fin (n+1) × Fin (n+1)) : Hilbert (A × B) :=
  match Encodable.decode (α := A) i.1.val, Encodable.decode (α := B) i.2.val with
  | some a, some b => coordinateBasis _ (a,b)
  | _, _ => 0

/-- A finite matrix as a finite-rank operator on the original coordinate Hilbert space. -/
def embedMatrix {d X : Type*} [Fintype d] (v : d → Hilbert X) (M : Matrix d d ℂ) : Operator X :=
  ∑ i, ∑ j, M i j • InnerProductSpace.rankOne ℂ (v i) (v j)

open Vendor.QuantumSSA in
/-- The actual unnormalized compressed marginals, embedded back in their original spaces. -/
def localEmbedded (s : Triple A B C) (n : ℕ) : Triple A B C where
  full := embedMatrix (finiteVector3 n) (localMatrix s n)
  middle := embedMatrix (finiteVector1 n) (ptrR (ptrL (assocMatrix (localMatrix s n))))
  left := embedMatrix (finiteVector2 n) (ptrR (localMatrix s n))
  right := embedMatrix (finiteVector2 n) (ptrL (assocMatrix (localMatrix s n)))

def tripleNormDistance (s t : Triple A B C) (k : Fin 4) : ℝ :=
  match k.val with
  | 0 => ‖t.full - s.full‖
  | 1 => ‖t.middle - s.middle‖
  | 2 => ‖t.left - s.left‖
  | _ => ‖t.right - s.right‖

def TripleDominated (s t : Triple A B C) : Prop :=
  ContractionDominated s.full t.full ∧ ContractionDominated s.middle t.middle ∧
  ContractionDominated s.left t.left ∧ ContractionDominated s.right t.right

/-- Finite matrices and embedded operators have exactly the same nonzero eigenvalues. -/
def LocalEmbeddedSpectraStatement (A B C : Type*) [Encodable A] [Encodable B]
    [Encodable C] : Prop :=
  ∀ (s : Triple A B C) (q : ℕ → Fin 4 → ℕ → ℝ), TripleDensity s →
    (∀ n k, LocalSpectrum s n k (q n k)) → ∀ n,
    TripleResolution (localEmbedded s n) (fun k i => localMass s n * q n k i)

/-- Slicing and positivity dominate each compressed marginal by a local contraction. -/
def LocalEmbeddedOrderStatement (A B C : Type*) [Encodable A] [Encodable B]
    [Encodable C] : Prop :=
  ∀ s : Triple A B C, Compatible s → TripleDensity s → ∀ n, TripleDominated s (localEmbedded s n)

/-- The finite-rank local marginals converge in operator norm to the actual marginals. -/
def LocalEmbeddedNormLimitStatement (A B C : Type*) [Encodable A] [Encodable B]
    [Encodable C] : Prop :=
  ∀ s : Triple A B C, Compatible s → TripleDensity s → ∀ k,
    Tendsto (fun n => tripleNormDistance s (localEmbedded s n) k) atTop (𝓝 0)

open Vendor.QuantumSSA in
theorem local_spectrum_existence
    (hpos : LocalMatrixPositiveStatement A B C)
    (hf0 : ∀ n, FiniteMatrixSpectrumStatement ((Fin (n+1) × Fin (n+1)) × Fin (n+1)))
    (hf1 : ∀ n, FiniteMatrixSpectrumStatement (Fin (n+1)))
    (hf2 : ∀ n, FiniteMatrixSpectrumStatement (Fin (n+1) × Fin (n+1))) :
    LocalSpectrumExistenceStatement A B C := by
  intro n k s hd
  let M := localNormalized s n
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

theorem local_spectral_bound
    (hembed : LocalEmbeddedSpectraStatement A B C) (horder : LocalEmbeddedOrderStatement A B C)
    (h0 : ContractionSpectrumBoundStatement (Hilbert ((A × B) × C)))
    (h1 : ContractionSpectrumBoundStatement (Hilbert B))
    (h2 : ContractionSpectrumBoundStatement (Hilbert (A × B)))
    (h3 : ContractionSpectrumBoundStatement (Hilbert (B × C))) : LocalSpectralBoundStatement A B C := by
  intro s p q hc hd hp hq n k i
  rcases hp with ⟨⟨v0,hv0⟩, ⟨v1,hv1⟩, ⟨v2,hv2⟩, ⟨v3,hv3⟩⟩
  rcases hembed s q hd hq n with ⟨⟨w0,hw0⟩, ⟨w1,hw1⟩, ⟨w2,hw2⟩, ⟨w3,hw3⟩⟩
  have hdom := horder s hc hd n
  fin_cases k
  · exact h0 _ _ _ _ _ _ hv0 hw0 hdom.1 i
  · exact h1 _ _ _ _ _ _ hv1 hw1 hdom.2.1 i
  · exact h2 _ _ _ _ _ _ hv2 hw2 hdom.2.2.1 i
  · exact h3 _ _ _ _ _ _ hv3 hw3 hdom.2.2.2 i

theorem spectral_limit_of_norm (hperturb : SpectralNormPerturbationStatement E)
    (T : E →L[ℂ] E) (S : ℕ → E →L[ℂ] E) (v : ℕ → E) (p : ℕ → ℝ)
    (q : ℕ → ℕ → ℝ) (hp : SpectralResolution T v p)
    (hq : ∀ n, ∃ w, SpectralResolution (S n) w (q n))
    (hlim : Tendsto (fun n => ‖S n-T‖) atTop (𝓝 0)) :
    ∀ i, Tendsto (fun n => q n i) atTop (𝓝 (p i)) := by
  intro i
  apply (tendsto_iff_norm_sub_tendsto_zero).2
  have hbound (n : ℕ) : |q n i-p i| ≤ ‖S n-T‖ := by
    obtain ⟨w,hw⟩ := hq n
    exact hperturb T (S n) v w p (q n) hp hw i
  simpa only [Real.norm_eq_abs] using squeeze_zero (fun _ => abs_nonneg _) hbound hlim

theorem local_spectral_limit
    (hembed : LocalEmbeddedSpectraStatement A B C) (hnorm : LocalEmbeddedNormLimitStatement A B C)
    (h0 : SpectralNormPerturbationStatement (Hilbert ((A × B) × C)))
    (h1 : SpectralNormPerturbationStatement (Hilbert B))
    (h2 : SpectralNormPerturbationStatement (Hilbert (A × B)))
    (h3 : SpectralNormPerturbationStatement (Hilbert (B × C))) : LocalSpectralLimitStatement A B C := by
  intro s p q hc hd hp hq k i
  rcases hp with ⟨⟨v0,hv0⟩, ⟨v1,hv1⟩, ⟨v2,hv2⟩, ⟨v3,hv3⟩⟩
  have he := hembed s q hd hq
  fin_cases k
  · exact spectral_limit_of_norm h0 _ _ v0 (p 0) _ hv0 (fun n => (he n).1) (hnorm s hc hd 0) i
  · exact spectral_limit_of_norm h1 _ _ v1 (p 1) _ hv1 (fun n => (he n).2.1) (hnorm s hc hd 1) i
  · exact spectral_limit_of_norm h2 _ _ v2 (p 2) _ hv2 (fun n => (he n).2.2.1) (hnorm s hc hd 2) i
  · exact spectral_limit_of_norm h3 _ _ v3 (p 3) _ hv3 (fun n => (he n).2.2.2) (hnorm s hc hd 3) i

end
end SFLean.Full.Entropy
