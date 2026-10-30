module

public import SFLean.Full.Entropy.Fix.FrameMatrices

@[expose] public section

/-!
Checked coordinate cutoffs for the SSA argument used at manuscript lines 4777 and 5303.
These definitions reuse the checked decoder throughout the matrix and marginal constructions.
-/

namespace SFLean.Full.Fix2.ENT
noncomputable section
open SFLean.Full.Entropy
open scoped BigOperators Topology ComplexOrder MatrixOrder
open Filter

variable {A B C : Type*} [Encodable A] [Encodable B] [Encodable C]

def finiteVector1V2 (n : ℕ) (i : Fin (n+1)) : Hilbert A :=
  Entropy.Fix.finiteVector1V2 n i

def finiteVector2V2 (n : ℕ) (i : Fin (n+1) × Fin (n+1)) : Hilbert (A × B) :=
  Entropy.Fix.finiteVector2V2 n i

def finiteVector3V2 (n : ℕ) (i : (Fin (n+1) × Fin (n+1)) × Fin (n+1)) :
    Hilbert ((A × B) × C) := Entropy.Fix.finiteVector3V2 n i

def localMatrixV2 (s : Triple A B C) (n : ℕ) := Entropy.Fix.localMatrixV2 s n

def localMassV2 (s : Triple A B C) (n : ℕ) : ℝ := Entropy.Fix.localMassV2 s n

def localNormalizedV2 (s : Triple A B C) (n : ℕ) := Entropy.Fix.localNormalizedV2 s n

def localEntropyV2 (s : Triple A B C) (n : ℕ) (k : Fin 4) : ℝ :=
  Entropy.Fix.localEntropyV2 s n k

def LocalSpectrumV2 (s : Triple A B C) (n : ℕ) (k : Fin 4) (p : ℕ → ℝ) : Prop :=
  Entropy.Fix.LocalSpectrumV2 s n k p

def LocalMatrixPositiveStatementV2 (A B C : Type*) [Encodable A] [Encodable B]
    [Encodable C] : Prop :=
  ∀ s : Triple A B C, TripleDensity s → ∀ n,
    (localNormalizedV2 s n).PosSemidef ∧ (localNormalizedV2 s n).trace.re ≤ 1

/-- The checked boxes exhaust each physical coordinate exactly once. -/
def LocalMassLimitStatementV2 (A B C : Type*) [Encodable A] [Encodable B]
    [Encodable C] : Prop :=
  ∀ s : Triple A B C, TripleDensity s → Tendsto (localMassV2 s) atTop (𝓝 1)

def LocalSpectrumExistenceStatementV2 (A B C : Type*) [Encodable A] [Encodable B]
    [Encodable C] : Prop :=
  ∀ n, ∀ k : Fin 4, ∀ s : Triple A B C, TripleDensity s →
    ∃ p, LocalSpectrumV2 s n k p

def LocalSpectralBoundStatementV2 (A B C : Type*) [Encodable A] [Encodable B]
    [Encodable C] : Prop :=
  ∀ (s : Triple A B C) (p : Fin 4 → ℕ → ℝ) (q : ℕ → Fin 4 → ℕ → ℝ),
    Compatible s → TripleDensity s → TripleResolution s p →
    (∀ n k, LocalSpectrumV2 s n k (q n k)) →
    ∀ n k i, localMassV2 s n * q n k i ≤ p k i

def LocalSpectralLimitStatementV2 (A B C : Type*) [Encodable A] [Encodable B]
    [Encodable C] : Prop :=
  ∀ (s : Triple A B C) (p : Fin 4 → ℕ → ℝ) (q : ℕ → Fin 4 → ℕ → ℝ),
    Compatible s → TripleDensity s → TripleResolution s p →
    (∀ n k, LocalSpectrumV2 s n k (q n k)) →
    ∀ k i, Tendsto (fun n => localMassV2 s n * q n k i) atTop (𝓝 (p k i))

theorem local_matrix_positive_v2 (A B C : Type*) [Encodable A] [Encodable B]
    [Encodable C] : LocalMatrixPositiveStatementV2 A B C :=
  Entropy.Fix.local_matrix_positive_v2 A B C

theorem local_mass_limit_v2 (A B C : Type*) [Encodable A] [Encodable B]
    [Encodable C] : LocalMassLimitStatementV2 A B C := by
  intro s hd
  change Tendsto (Entropy.Fix.localMassV2 s) atTop (𝓝 1)
  simpa only [Function.comp_def, ← Entropy.Fix.localMass_eq_codeBox] using
    (Entropy.Fix.decodedDiagonal_hasSum s hd).comp Entropy.Fix.codeBox_tendsto

/-- Zero slots are removed before asserting orthonormality. -/
theorem nonzero_slots_orthonormal {X d : Type*} (v : d → Hilbert X)
    (hv : Entropy.Fix.PaddedFrame v) :
    Orthonormal ℂ (fun i : {i // v i ≠ 0} => v i.val) := by
  constructor
  · intro i
    exact (hv.1 i.val).resolve_left i.property
  · intro i j hij
    exact hv.2 i.val j.val (fun h => hij (Subtype.ext h))

def FiniteDecodedFramesStatementV2 (A B C : Type*) [Encodable A] [Encodable B]
    [Encodable C] : Prop :=
  ∀ n,
    Orthonormal ℂ (fun i : {i // finiteVector3V2 (A := A) (B := B) (C := C) n i ≠ 0} =>
      finiteVector3V2 (A := A) (B := B) (C := C) n i.val) ∧
    Orthonormal ℂ (fun i : {i // finiteVector1V2 (A := B) n i ≠ 0} =>
      finiteVector1V2 (A := B) n i.val) ∧
    Orthonormal ℂ (fun i : {i // finiteVector2V2 (A := A) (B := B) n i ≠ 0} =>
      finiteVector2V2 (A := A) (B := B) n i.val) ∧
    Orthonormal ℂ (fun i : {i // finiteVector2V2 (A := B) (B := C) n i ≠ 0} =>
      finiteVector2V2 (A := B) (B := C) n i.val)

theorem finite_decoded_frames_v2 (A B C : Type*) [Encodable A] [Encodable B]
    [Encodable C] : FiniteDecodedFramesStatementV2 A B C := by
  intro n
  obtain ⟨h0,h1,h2,h3⟩ := Entropy.Fix.finite_decoded_frames_v2 A B C n
  exact ⟨nonzero_slots_orthonormal _ h0, nonzero_slots_orthonormal _ h1,
    nonzero_slots_orthonormal _ h2, nonzero_slots_orthonormal _ h3⟩

/-- Positivity resolves the branch where normalization divides by a zero trace. -/
theorem positive_matrix_eq_zero_of_trace_re_eq_zero {d : Type*} [Fintype d]
    (M : Matrix d d ℂ) (hM : M.PosSemidef) (ht : M.trace.re = 0) : M = 0 := by
  apply hM.trace_eq_zero_iff.mp
  apply Complex.ext
  · exact ht
  · exact (Complex.nonneg_iff.mp hM.trace_nonneg).2.symm

theorem local_matrix_eq_zero_of_mass_eq_zero (s : Triple A B C) (hd : TripleDensity s)
    (n : ℕ) (hz : localMassV2 s n = 0) : localMatrixV2 s n = 0 := by
  exact positive_matrix_eq_zero_of_trace_re_eq_zero _
    (Entropy.Fix.positive_gram_matrix s.full hd.1.1 (finiteVector3V2 n)) hz

end
end SFLean.Full.Fix2.ENT
