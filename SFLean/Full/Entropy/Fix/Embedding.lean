module

public import SFLean.Full.Entropy.Fix.Approximation

@[expose] public section

namespace SFLean.Full.Entropy.Fix
noncomputable section
open scoped BigOperators Topology ComplexOrder MatrixOrder

/-- A finite orthonormal family with zero slots and a matrix supported on its genuine slots. -/
def PaddedFrameMatrix {X d : Type*} [Fintype d]
    (v : d → Hilbert X) (M : Matrix d d ℂ) : Prop :=
  (∀ i, v i = 0 ∨ ‖v i‖ = 1) ∧
  (∀ i j, i ≠ j → inner ℂ (v i) (v j) = 0) ∧ M.PosSemidef ∧
  (∀ i, v i = 0 → ∀ j, M i j = 0 ∧ M j i = 0)

/-- Finite spectral transport, including the zero-trace branch of normalization. -/
def FinitePaddedSpectrumStatementV2 (X : Type*) : Prop :=
  ∀ (d : Type) [Fintype d] [DecidableEq d] (v : d → Hilbert X) (M : Matrix d d ℂ),
    PaddedFrameMatrix v M → ∀ q : ℕ → ℝ, MatrixSpectrum (normalizedMatrix M) q →
      ∃ w, SpectralResolution (embedMatrix v M) w (fun i => M.trace.re * q i)

open Vendor.QuantumSSA in
/-- The four concrete checked-cutoff matrices satisfy the finite spectral transport interface. -/
def LocalFrameMatricesStatementV2 (A B C : Type*) [Encodable A] [Encodable B]
    [Encodable C] : Prop :=
  ∀ s : Triple A B C, TripleDensity s → ∀ n,
    PaddedFrameMatrix (finiteVector3V2 (A := A) (B := B) (C := C) n) (localMatrixV2 s n) ∧
    PaddedFrameMatrix (finiteVector1V2 (A := B) n) (ptrR (ptrL (assocMatrix (localMatrixV2 s n)))) ∧
    PaddedFrameMatrix (finiteVector2V2 (A := A) (B := B) n) (ptrR (localMatrixV2 s n)) ∧
    PaddedFrameMatrix (finiteVector2V2 (A := B) (B := C) n) (ptrL (assocMatrix (localMatrixV2 s n)))

open Vendor.QuantumSSA in
theorem normalized_ptrR {d e : Type*} [Fintype d] [Fintype e]
    (M : Matrix (d × e) (d × e) ℂ) :
    normalizedMatrix (ptrR M) = ptrR (normalizedMatrix M) := by
  ext i j
  simp [normalizedMatrix, trace_ptrR, ptrR, Matrix.smul_apply, Finset.mul_sum]

open Vendor.QuantumSSA in
theorem normalized_ptrL {d e : Type*} [Fintype d] [Fintype e] [DecidableEq d]
    [DecidableEq e] (M : Matrix (d × e) (d × e) ℂ) :
    normalizedMatrix (ptrL M) = ptrL (normalizedMatrix M) := by
  have ht : (ptrL M).trace = M.trace := by
    rw [ptrL_eq_swap, trace_ptrR, reindexHom_trace]
  ext i j
  simp [normalizedMatrix, ht, ptrL, Matrix.smul_apply,
    Finset.mul_sum]

open Vendor.QuantumSSA in
theorem local_embedded_spectra_v2 {A B C : Type*} [Encodable A] [Encodable B] [Encodable C]
    (hframe : LocalFrameMatricesStatementV2 A B C)
    (h0 : FinitePaddedSpectrumStatementV2 ((A × B) × C))
    (h1 : FinitePaddedSpectrumStatementV2 B)
    (h2 : FinitePaddedSpectrumStatementV2 (A × B))
    (h3 : FinitePaddedSpectrumStatementV2 (B × C)) : LocalEmbeddedSpectraStatementV2 A B C := by
  intro s q hd hq n
  obtain ⟨hf0,hf1,hf2,hf3⟩ := hframe s hd n
  let M := localMatrixV2 s n
  have htR : (ptrL (assocMatrix M)).trace = M.trace := by
    rw [ptrL_eq_swap, trace_ptrR, reindexHom_trace]
    exact reindexHom_trace _ _
  have htB : (ptrR (ptrL (assocMatrix M))).trace = M.trace := by rw [trace_ptrR, htR]
  have hnA : normalizedMatrix (assocMatrix M) = assocMatrix (normalizedMatrix M) := by
    have htA : (assocMatrix M).trace = M.trace := reindexHom_trace _ _
    simp only [normalizedMatrix, htA]
    ext i j
    rfl
  refine ⟨h0 _ _ M hf0 (q n 0) (hq n 0), ?_, ?_, ?_⟩
  · have hs : MatrixSpectrum (normalizedMatrix (ptrR (ptrL (assocMatrix M)))) (q n 1) := by
      rw [normalized_ptrR, normalized_ptrL, hnA]
      exact hq n 1
    have h := h1 _ _ (ptrR (ptrL (assocMatrix M))) hf1 (q n 1) hs
    rw [htB] at h
    exact h
  · have hs : MatrixSpectrum (normalizedMatrix (ptrR M)) (q n 2) := by
      rw [normalized_ptrR]
      exact hq n 2
    have h := h2 _ _ (ptrR M) hf2 (q n 2) hs
    rw [trace_ptrR] at h
    exact h
  · have hs : MatrixSpectrum (normalizedMatrix (ptrL (assocMatrix M))) (q n 3) := by
      rw [normalized_ptrL, hnA]
      exact hq n 3
    have h := h3 _ _ (ptrL (assocMatrix M)) hf3 (q n 3) hs
    rw [htR] at h
    exact h

end
end SFLean.Full.Entropy.Fix
