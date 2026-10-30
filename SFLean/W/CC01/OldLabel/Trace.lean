module

public import SFLean.W.CC01.OldLabel.Spectrum
public import SFLean.W.CC01.OldLabel.Density
public import SFLean.Full.Contrib.CC01.OldLabel.Residuals
public import SFLean.W.F2OP001.TorusTrace
public import SFLean.W.F2OP007.SpectralData

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CC01.OldLabel
open SFLean.Full.Operators SFLean.Full.Normal SFLean.Full.Defs
open SFLean.Full.Contrib.CC01.OldLabel

theorem OldLabelRowCarrierStatement_holds : OldLabelRowCarrierStatement := by
  intro n L a β ha hne
  exact Filter.Eventually.of_forall (oldKernelRow_mem_space n L a (Paths.halfDuration β))

theorem distinguishedPermutationTrace_of_rows
    (hcarrier : OldLabelRowCarrierStatement)
    (hcoeff : OldLabelRowCoefficientStatement) : DistinguishedPermutationTraceStatement := by
  intro n L a β ha hne
  obtain ⟨e, he⟩ := distinguishedEigenbasis n L a ha hne
  have hs := (spectralJets_spec _ _ _ (distinguishedSpectrum n L a ha hne).1).1
  rw [permutation_trace_eq_row_norm]
  calc
    distinguishedHeat n L a β.val = ∑' j, ENNReal.ofReal
        (Real.exp (-(Paths.halfDuration β).val *
          (minmax scalar (distinguishedDomain n L a) kinetic j).toReal) ^ 2) := by
      apply tsum_congr
      intro j
      exact heatWeight_half_square β _ (hs j).1 (hs j).2
    _ = _ := (row_norm_trace (torusLaw (n + 1) L)
      (physicalSpace (distinguishedDomain n L a)) e
      (oldKernelRow n L a (Paths.halfDuration β))
      (fun j => Real.exp (-(Paths.halfDuration β).val *
        (minmax scalar (distinguishedDomain n L a) kinetic j).toReal))
      (hcarrier n L a β ha hne) (fun j => by
        simpa only [he] using hcoeff n L a β ha hne j)).symm

theorem distinguishedPermutationTrace_of_coefficients
    (hcoeff : OldLabelRowCoefficientStatement) : DistinguishedPermutationTraceStatement :=
  distinguishedPermutationTrace_of_rows OldLabelRowCarrierStatement_holds hcoeff

theorem bosePermutationTrace_of_coefficients
    (hcoeff : BoseRowCoefficientStatement) : BosePermutationTraceStatement := by
  apply NIX020.bosePermutationTrace_of_diagonalTrace
  intro N hN L a T ha hne
  have hs := F2OP007.torus_minmax_exists N hN L a ha hne
  obtain ⟨e, he⟩ := spectral_basis _ _ _ hs
  apply F2OP001.torus_diagonalTrace_of_coefficients N L a T
    (spectralJets_spec _ _ _ hs).1 e
  intro j
  have hc := hcoeff N hN L a (SFLean.Full.Fix2.OP.duration T) ha hne j
  filter_upwards [hc] with X hX
  change ‖inner ℂ (e j : TorusL2 N L)
    (F2OP001.boseKernelRow N L a
      (Paths.halfDuration (SFLean.Full.Fix2.OP.duration T)) X)‖ ^ 2 = _
  simpa only [he, norm_inner_symm] using hX

theorem partialBoseTraceComparison_of_permutationTraces
    (hfull : BosePermutationTraceStatement)
    (hdist : DistinguishedPermutationTraceStatement) : PartialBoseTraceComparisonStatement := by
  intro n L a β ha hβ hne
  let t : Paths.Duration := ⟨β, hβ⟩
  have he : distinguishedHeat n L a β ≤
      ((n + 1 : ℕ) : ℝ≥0∞) * canonicalHeat (n + 1) L a β := by
    rw [hdist n L a t ha hne, hfull (n + 1) (Nat.succ_pos _) L a t ha hne,
      ← NIX021.oldKernelAverage_diagonal,
      ← NIX020.pathPartition_eq_permutationAverage]
    exact NIX021.oldKernelAverage_diagonal_le_partition n L a t
  have hf : canonicalHeat (n + 1) L a β ≠ ⊤ := by
    rw [hfull (n + 1) (Nat.succ_pos _) L a t ha hne,
      ← NIX020.pathPartition_eq_permutationAverage]
    exact PATH024.NormalizerFiniteStatement_holds
      PATH009.GaussianLatticeBoundStatement_holds Paths.OAIBridge.euclidean_endpoint
      (n + 1) L a t ⟨Nat.succ_le_succ (Nat.zero_le n), ha, hne⟩
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hf) he
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, canonicalZ] using hr

theorem partialBoseTraceComparison_of_rows
    (hold : OldLabelRowCoefficientStatement)
    (hfull : BoseRowCoefficientStatement) : PartialBoseTraceComparisonStatement :=
  partialBoseTraceComparison_of_permutationTraces
    (bosePermutationTrace_of_coefficients hfull)
    (distinguishedPermutationTrace_of_coefficients hold)

end SFLean.Full.W.CC01.OldLabel
