module

public import SFLean.Full.Fix2.ENT.Approximation

@[expose] public section

namespace SFLean.Full.Fix2.ENT
noncomputable section
open SFLean.Full.Entropy
open scoped ComplexOrder

/-- Only the positive-trace finite transport remains after the zero-trace case is proved. -/
def PositivePaddedSpectrumStatementV2 (X : Type*) : Prop :=
  ∀ (d : Type) [Fintype d] [DecidableEq d] (v : d → Hilbert X) (M : Matrix d d ℂ),
    Entropy.Fix.PaddedFrameMatrix v M → 0 < M.trace.re →
    ∀ q : ℕ → ℝ, MatrixSpectrum (normalizedMatrix M) q →
      ∃ w, SpectralResolution (embedMatrix v M) w (fun i => M.trace.re * q i)

theorem zero_spectral_resolution (X : Type*) :
    SpectralResolution (0 : Operator X) (fun _ : ℕ => 0) (fun _ : ℕ => 0) := by
  refine ⟨fun _ _ _ => le_rfl, fun _ => le_rfl, fun _ => ?_, fun _ _ _ => ?_, fun x => ?_⟩
  · simp
  · simp
  · simpa using (hasSum_zero : HasSum (fun _ : ℕ => (0 : Hilbert X)) 0)

theorem finite_padded_spectrum_v2 (X : Type*)
    (hpositive : PositivePaddedSpectrumStatementV2 X) : FinitePaddedSpectrumStatementV2 X := by
  intro d _ _ v M hf q hq
  by_cases hz : M.trace.re = 0
  · have hzero := positive_matrix_eq_zero_of_trace_re_eq_zero M hf.2.2.1 hz
    refine ⟨fun _ => 0, ?_⟩
    simpa only [hz, zero_mul, hzero, embedMatrix, Matrix.zero_apply,
      zero_smul, Finset.sum_const_zero, Matrix.trace_zero, Complex.zero_re] using
      zero_spectral_resolution X
  · exact hpositive d v M hf
      (lt_of_le_of_ne (Complex.nonneg_iff.mp hf.2.2.1.trace_nonneg).1 (Ne.symm hz)) q hq

theorem local_embedded_spectra_from_positive_v2 {A B C : Type*}
    [Encodable A] [Encodable B] [Encodable C]
    (h0 : PositivePaddedSpectrumStatementV2 ((A × B) × C))
    (h1 : PositivePaddedSpectrumStatementV2 B)
    (h2 : PositivePaddedSpectrumStatementV2 (A × B))
    (h3 : PositivePaddedSpectrumStatementV2 (B × C)) : LocalEmbeddedSpectraStatementV2 A B C :=
  local_embedded_spectra_v2 (finite_padded_spectrum_v2 _ h0) (finite_padded_spectrum_v2 _ h1)
    (finite_padded_spectrum_v2 _ h2) (finite_padded_spectrum_v2 _ h3)

end
end SFLean.Full.Fix2.ENT
