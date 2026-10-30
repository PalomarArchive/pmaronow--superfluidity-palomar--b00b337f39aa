module

public import SFLean.Full.Entropy.Spectra
public import SFLean.Full.Entropy.Vendor.StrongSubadditivity

@[expose] public section

namespace SFLean.Full.Entropy
noncomputable section
open scoped BigOperators Topology ComplexOrder MatrixOrder
open Filter

/-- Only actual operators are stored; all state and marginal requirements are separate. -/
structure Triple (A B C : Type*) where
  full : Operator ((A × B) × C)
  middle : Operator B
  left : Operator (A × B)
  right : Operator (B × C)

variable {A B C : Type*}

def Compatible (s : Triple A B C) : Prop :=
  Marginal (Equiv.refl _) s.full s.left ∧
  Marginal (splitBC A B C) s.full s.right ∧
  Marginal (Equiv.prodComm A B) s.left s.middle

def TripleDensity (s : Triple A B C) : Prop :=
  Density (coordinateBasis _) s.full ∧ Density (coordinateBasis _) s.middle ∧
  Density (coordinateBasis _) s.left ∧ Density (coordinateBasis _) s.right

def TripleFinite (s : Triple A B C) : Prop :=
  FiniteEntropy (coordinateBasis _) s.full ∧ FiniteEntropy (coordinateBasis _) s.middle ∧
  FiniteEntropy (coordinateBasis _) s.left ∧ FiniteEntropy (coordinateBasis _) s.right

def tripleEntropy (s : Triple A B C) (i : Fin 4) : ℝ :=
  match i.val with
  | 0 => entropy (coordinateBasis _) s.full
  | 1 => entropy (coordinateBasis _) s.middle
  | 2 => entropy (coordinateBasis _) s.left
  | _ => entropy (coordinateBasis _) s.right

def TripleResolution (s : Triple A B C) (p : Fin 4 → ℕ → ℝ) : Prop :=
  (∃ v, SpectralResolution s.full v (p 0)) ∧
  (∃ v, SpectralResolution s.middle v (p 1)) ∧
  (∃ v, SpectralResolution s.left v (p 2)) ∧
  (∃ v, SpectralResolution s.right v (p 3))

/-- [BEC] energy:271–279, finite-entropy SSA on the full labelled Hilbert space. -/
def StrongSubadditivityStatement (A B C : Type*) : Prop :=
  ∀ s : Triple A B C, Compatible s → TripleDensity s → TripleFinite s →
    tripleEntropy s 0 + tripleEntropy s 1 ≤ tripleEntropy s 2 + tripleEntropy s 3

variable [Encodable A] [Encodable B] [Encodable C]

/-- Decoding pads missing coordinates by zero, retaining nonempty finite matrix factors. -/
def finiteVector3 (n : ℕ) (i : (Fin (n+1) × Fin (n+1)) × Fin (n+1)) :
    Hilbert ((A × B) × C) :=
  match Encodable.decode (α := A) i.1.1.val, Encodable.decode (α := B) i.1.2.val,
      Encodable.decode (α := C) i.2.val with
  | some a, some b, some c => coordinateBasis _ ((a,b),c)
  | _, _, _ => 0

def localMatrix (s : Triple A B C) (n : ℕ) :
    Matrix ((Fin (n+1) × Fin (n+1)) × Fin (n+1))
      ((Fin (n+1) × Fin (n+1)) × Fin (n+1)) ℂ :=
  fun i j => inner ℂ (finiteVector3 n i) (s.full (finiteVector3 n j))

def localMass (s : Triple A B C) (n : ℕ) : ℝ := (localMatrix s n).trace.re

def localNormalized (s : Triple A B C) (n : ℕ) := normalizedMatrix (localMatrix s n)

open Vendor.QuantumSSA in
/-- Exact finite partial traces, in the order ABC, B, AB, BC. -/
def localEntropy (s : Triple A B C) (n : ℕ) (i : Fin 4) : ℝ :=
  let M := localNormalized s n
  match i.val with
  | 0 => matrixEntropy M
  | 1 => matrixEntropy (ptrR (ptrL (assocMatrix M)))
  | 2 => matrixEntropy (ptrR M)
  | _ => matrixEntropy (ptrL (assocMatrix M))

open Vendor.QuantumSSA in
def LocalSpectrum (s : Triple A B C) (n : ℕ) (i : Fin 4) (p : ℕ → ℝ) : Prop :=
  let M := localNormalized s n
  match i.val with
  | 0 => MatrixSpectrum M p
  | 1 => MatrixSpectrum (ptrR (ptrL (assocMatrix M))) p
  | 2 => MatrixSpectrum (ptrR M) p
  | _ => MatrixSpectrum (ptrL (assocMatrix M)) p

/-- Sorted finite spectra of the four concrete compressed matrices. -/
def LocalSpectrumExistenceStatement (A B C : Type*) [Encodable A] [Encodable B]
    [Encodable C] : Prop :=
  ∀ n, ∀ k : Fin 4, ∀ s : Triple A B C, TripleDensity s →
    ∃ p, LocalSpectrum s n k p

/-- Finite compression is positive; its trace is at most one after normalization. -/
def LocalMatrixPositiveStatement (A B C : Type*) [Encodable A] [Encodable B]
    [Encodable C] : Prop :=
  ∀ s : Triple A B C, TripleDensity s → ∀ n,
    (localNormalized s n).PosSemidef ∧ (localNormalized s n).trace.re ≤ 1

/-- Scalar normalization tends to one along increasing local tensor projections. -/
def LocalMassLimitStatement (A B C : Type*) [Encodable A] [Encodable B]
    [Encodable C] : Prop :=
  ∀ s : Triple A B C, TripleDensity s → Tendsto (localMass s) atTop (𝓝 1)

/-- Unnormalized marginal spectra are bounded by the original marginal spectra. -/
def LocalSpectralBoundStatement (A B C : Type*) [Encodable A] [Encodable B]
    [Encodable C] : Prop :=
  ∀ (s : Triple A B C) (p : Fin 4 → ℕ → ℝ) (q : ℕ → Fin 4 → ℕ → ℝ),
    Compatible s → TripleDensity s → TripleResolution s p →
    (∀ n k, LocalSpectrum s n k (q n k)) →
    ∀ n k i, localMass s n * q n k i ≤ p k i

/-- Eigenvalue convergence is stated before normalization, so no zero divisor is suppressed. -/
def LocalSpectralLimitStatement (A B C : Type*) [Encodable A] [Encodable B]
    [Encodable C] : Prop :=
  ∀ (s : Triple A B C) (p : Fin 4 → ℕ → ℝ) (q : ℕ → Fin 4 → ℕ → ℝ),
    Compatible s → TripleDensity s → TripleResolution s p →
    (∀ n k, LocalSpectrum s n k (q n k)) →
    ∀ k i, Tendsto (fun n => localMass s n * q n k i) atTop (𝓝 (p k i))

/-- Finite SSA is supplied by the compiled donor, including singular matrices. -/
def FiniteStrongSubadditivityStatement (n : ℕ) : Prop :=
  ∀ M : Matrix ((Fin (n+1) × Fin (n+1)) × Fin (n+1))
      ((Fin (n+1) × Fin (n+1)) × Fin (n+1)) ℂ,
    M.PosSemidef →
    matrixEntropy M + matrixEntropy (Vendor.QuantumSSA.ptrR
      (Vendor.QuantumSSA.ptrL (Vendor.QuantumSSA.assocMatrix M))) ≤
      matrixEntropy (Vendor.QuantumSSA.ptrR M) +
        matrixEntropy (Vendor.QuantumSSA.ptrL (Vendor.QuantumSSA.assocMatrix M))

theorem finite_strong_subadditivity (n : ℕ) : FiniteStrongSubadditivityStatement n := by
  intro M hM
  exact Vendor.QuantumSSA.strong_subadditivity hM

theorem local_spectrum_facts (s : Triple A B C) (n : ℕ) (k : Fin 4) (p : ℕ → ℝ)
    (h : LocalSpectrum s n k p) :
    (∀ i, p i ∈ Set.Icc 0 1) ∧ HasSum (fun i => Real.negMulLog (p i)) (localEntropy s n k) := by
  fin_cases k <;> exact ⟨h.choose_spec.choose_spec.2.1, h.choose_spec.choose_spec.2.2.2⟩

omit [Encodable A] [Encodable B] [Encodable C] in
theorem triple_resolution_facts (s : Triple A B C) (p : Fin 4 → ℕ → ℝ)
    (hd : TripleDensity s) (hf : TripleFinite s) (hp : TripleResolution s p)
    (h0 : SpectralEntropyTraceStatement (coordinateBasis ((A × B) × C)))
    (h1 : SpectralEntropyTraceStatement (coordinateBasis B))
    (h2 : SpectralEntropyTraceStatement (coordinateBasis (A × B)))
    (h3 : SpectralEntropyTraceStatement (coordinateBasis (B × C))) :
    ∀ k, (∀ i, p k i ∈ Set.Icc 0 1) ∧ Summable (p k) ∧
      HasSum (fun i => Real.negMulLog (p k i)) (tripleEntropy s k) := by
  have finish (r : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i) (hs : HasSum r 1) (S : ℝ)
      (hS : HasSum (fun i => Real.negMulLog (r i)) S) :
      (∀ i, r i ∈ Set.Icc 0 1) ∧ Summable r ∧ HasSum (fun i => Real.negMulLog (r i)) S := by
    refine ⟨fun i => ⟨hr i, ?_⟩, hs.summable, hS⟩
    simpa only [hs.tsum_eq] using hs.summable.le_tsum i (fun j _ => hr j)
  rcases hp with ⟨⟨v0,hv0⟩, ⟨v1,hv1⟩, ⟨v2,hv2⟩, ⟨v3,hv3⟩⟩
  intro k
  fin_cases k
  · exact finish _ hv0.2.1 (h0 _ hd.1 hf.1 _ _ hv0).1 _ (h0 _ hd.1 hf.1 _ _ hv0).2
  · exact finish _ hv1.2.1 (h1 _ hd.2.1 hf.2.1 _ _ hv1).1 _ (h1 _ hd.2.1 hf.2.1 _ _ hv1).2
  · exact finish _ hv2.2.1 (h2 _ hd.2.2.1 hf.2.2.1 _ _ hv2).1 _ (h2 _ hd.2.2.1 hf.2.2.1 _ _ hv2).2
  · exact finish _ hv3.2.1 (h3 _ hd.2.2.2 hf.2.2.2 _ _ hv3).1 _ (h3 _ hd.2.2.2 hf.2.2.2 _ _ hv3).2

/-- Assembly of continuum SSA from the stated spectral and local-compression nodes. -/
theorem strong_subadditivity
    (hres0 : PositiveSpectralResolutionStatement (coordinateBasis ((A × B) × C)))
    (hres1 : PositiveSpectralResolutionStatement (coordinateBasis B))
    (hres2 : PositiveSpectralResolutionStatement (coordinateBasis (A × B)))
    (hres3 : PositiveSpectralResolutionStatement (coordinateBasis (B × C)))
    (hent0 : SpectralEntropyTraceStatement (coordinateBasis ((A × B) × C)))
    (hent1 : SpectralEntropyTraceStatement (coordinateBasis B))
    (hent2 : SpectralEntropyTraceStatement (coordinateBasis (A × B)))
    (hent3 : SpectralEntropyTraceStatement (coordinateBasis (B × C)))
    (hmat : LocalSpectrumExistenceStatement A B C)
    (hpos : LocalMatrixPositiveStatement A B C)
    (hmass : LocalMassLimitStatement A B C)
    (hbound : LocalSpectralBoundStatement A B C)
    (hlim : LocalSpectralLimitStatement A B C) : StrongSubadditivityStatement A B C := by
  intro s hc hd hf
  obtain ⟨v0,p0,hp0⟩ := hres0 _ hd.1
  obtain ⟨v1,p1,hp1⟩ := hres1 _ hd.2.1
  obtain ⟨v2,p2,hp2⟩ := hres2 _ hd.2.2.1
  obtain ⟨v3,p3,hp3⟩ := hres3 _ hd.2.2.2
  let p : Fin 4 → ℕ → ℝ := ![p0,p1,p2,p3]
  have hp : TripleResolution s p := ⟨⟨v0,hp0⟩, ⟨v1,hp1⟩, ⟨v2,hp2⟩, ⟨v3,hp3⟩⟩
  have hpF := triple_resolution_facts s p hd hf hp hent0 hent1 hent2 hent3
  choose q hq using fun n k => hmat n k s hd
  have hqF := fun n k => local_spectrum_facts s n k (q n k) (hq n k)
  have hz := hmass s hd
  have hzpos : ∀ᶠ n in atTop, 1/2 < localMass s n :=
    (tendsto_order.1 hz).1 _ (by norm_num)
  have hqdom : ∀ k, ∀ᶠ n in atTop, ∀ i, q n k i ≤ 2 * p k i := by
    intro k
    filter_upwards [hzpos] with n hn i
    have hh := hbound s p q hc hd hp hq n k i
    have hnonneg := (hqF n k).1 i
    nlinarith [hnonneg.1]
  have hqlim : ∀ k i, Tendsto (fun n => q n k i) atTop (𝓝 (p k i)) := by
    intro k i
    have h := (hlim s p q hc hd hp hq k i).div hz (by norm_num : (1:ℝ) ≠ 0)
    have heq : (fun n => localMass s n * q n k i / localMass s n) =ᶠ[atTop]
        (fun n => q n k i) := by
      filter_upwards [hzpos] with n hn
      exact mul_div_cancel_left₀ _ (ne_of_gt (lt_trans (by norm_num) hn))
    simpa only [div_one] using h.congr' heq
  have hEnt : ∀ k, Tendsto (fun n => localEntropy s n k) atTop (𝓝 (tripleEntropy s k)) := by
    intro k
    have h := dominated_entropy_limit (p k) (fun n => q n k) 2 (by norm_num)
      (hpF k).1 (hpF k).2.1 (hpF k).2.2.summable (fun n i => (hqF n k).1 i)
      (hqdom k) (hqlim k)
    simpa only [(fun n => (hqF n k).2.tsum_eq), (hpF k).2.2.tsum_eq] using h
  exact le_of_tendsto_of_tendsto ((hEnt 0).add (hEnt 1)) ((hEnt 2).add (hEnt 3))
    (Eventually.of_forall (fun n => finite_strong_subadditivity n _ (hpos s hd n).1))

end
end SFLean.Full.Entropy
