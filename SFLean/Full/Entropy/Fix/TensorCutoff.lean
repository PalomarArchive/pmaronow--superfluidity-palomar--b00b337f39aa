module

public import SFLean.Full.Entropy.Approximation

@[expose] public section

/-!
Corrected tensor cutoffs for [BEC] energy:271–279.
The checked decoder assigns each retained coordinate exactly one slot.
No additional condition is imposed on the supplied encoding data.
-/

namespace SFLean.Full.Entropy.Fix
noncomputable section
open scoped BigOperators Topology ComplexOrder MatrixOrder
open Filter

variable {A B C : Type*} [Encodable A] [Encodable B] [Encodable C]

def finiteVector1V2 {A : Type*} [Encodable A] (n : ℕ) (i : Fin (n+1)) : Hilbert A :=
  match Encodable.decode₂ A i.val with
  | some a => coordinateBasis _ a
  | none => 0

def finiteVector2V2 {A B : Type*} [Encodable A] [Encodable B] (n : ℕ)
    (i : Fin (n+1) × Fin (n+1)) : Hilbert (A × B) :=
  match Encodable.decode₂ A i.1.val, Encodable.decode₂ B i.2.val with
  | some a, some b => coordinateBasis _ (a,b)
  | _, _ => 0

/-- Decoding pads missing coordinates by zero, retaining nonempty finite matrix factors. -/
def finiteVector3V2 (n : ℕ) (i : (Fin (n+1) × Fin (n+1)) × Fin (n+1)) :
    Hilbert ((A × B) × C) :=
  match Encodable.decode₂ A i.1.1.val, Encodable.decode₂ B i.1.2.val,
      Encodable.decode₂ C i.2.val with
  | some a, some b, some c => coordinateBasis _ ((a,b),c)
  | _, _, _ => 0

def localMatrixV2 (s : Triple A B C) (n : ℕ) :
    Matrix ((Fin (n+1) × Fin (n+1)) × Fin (n+1))
      ((Fin (n+1) × Fin (n+1)) × Fin (n+1)) ℂ :=
  fun i j => inner ℂ (finiteVector3V2 n i) (s.full (finiteVector3V2 n j))

def localMassV2 (s : Triple A B C) (n : ℕ) : ℝ := (localMatrixV2 s n).trace.re

def localNormalizedV2 (s : Triple A B C) (n : ℕ) := normalizedMatrix (localMatrixV2 s n)

open Vendor.QuantumSSA in
/-- Exact finite partial traces, in the order ABC, B, AB, BC. -/
def localEntropyV2 (s : Triple A B C) (n : ℕ) (i : Fin 4) : ℝ :=
  let M := localNormalizedV2 s n
  match i.val with
  | 0 => matrixEntropy M
  | 1 => matrixEntropy (ptrR (ptrL (assocMatrix M)))
  | 2 => matrixEntropy (ptrR M)
  | _ => matrixEntropy (ptrL (assocMatrix M))

open Vendor.QuantumSSA in
def LocalSpectrumV2 (s : Triple A B C) (n : ℕ) (i : Fin 4) (p : ℕ → ℝ) : Prop :=
  let M := localNormalizedV2 s n
  match i.val with
  | 0 => MatrixSpectrum M p
  | 1 => MatrixSpectrum (ptrR (ptrL (assocMatrix M))) p
  | 2 => MatrixSpectrum (ptrR M) p
  | _ => MatrixSpectrum (ptrL (assocMatrix M)) p

/-- Sorted finite spectra of the four concrete compressed matrices. -/
def LocalSpectrumExistenceStatementV2 (A B C : Type*) [Encodable A] [Encodable B]
    [Encodable C] : Prop :=
  ∀ n, ∀ k : Fin 4, ∀ s : Triple A B C, TripleDensity s →
    ∃ p, LocalSpectrumV2 s n k p

/-- Finite compression is positive; its trace is at most one after normalization. -/
def LocalMatrixPositiveStatementV2 (A B C : Type*) [Encodable A] [Encodable B]
    [Encodable C] : Prop :=
  ∀ s : Triple A B C, TripleDensity s → ∀ n,
    (localNormalizedV2 s n).PosSemidef ∧ (localNormalizedV2 s n).trace.re ≤ 1

/-- Scalar normalization tends to one along increasing local tensor projections. -/
def LocalMassLimitStatementV2 (A B C : Type*) [Encodable A] [Encodable B]
    [Encodable C] : Prop :=
  ∀ s : Triple A B C, TripleDensity s → Tendsto (localMassV2 s) atTop (𝓝 1)

/-- Unnormalized marginal spectra are bounded by the original marginal spectra. -/
def LocalSpectralBoundStatementV2 (A B C : Type*) [Encodable A] [Encodable B]
    [Encodable C] : Prop :=
  ∀ (s : Triple A B C) (p : Fin 4 → ℕ → ℝ) (q : ℕ → Fin 4 → ℕ → ℝ),
    Compatible s → TripleDensity s → TripleResolution s p →
    (∀ n k, LocalSpectrumV2 s n k (q n k)) →
    ∀ n k i, localMassV2 s n * q n k i ≤ p k i

/-- Eigenvalue convergence is stated before normalization, so no zero divisor is suppressed. -/
def LocalSpectralLimitStatementV2 (A B C : Type*) [Encodable A] [Encodable B]
    [Encodable C] : Prop :=
  ∀ (s : Triple A B C) (p : Fin 4 → ℕ → ℝ) (q : ℕ → Fin 4 → ℕ → ℝ),
    Compatible s → TripleDensity s → TripleResolution s p →
    (∀ n k, LocalSpectrumV2 s n k (q n k)) →
    ∀ k i, Tendsto (fun n => localMassV2 s n * q n k i) atTop (𝓝 (p k i))


end
end SFLean.Full.Entropy.Fix
