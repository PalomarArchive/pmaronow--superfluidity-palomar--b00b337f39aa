module

public import SFLean.Full.Contrib.DEDUP12.TraceNodes

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.DEDUP12
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.DEDUP12

/-- Dropping the permutations which move the new label costs exactly one
factor of the particle number, for every geometry, field and kernel. -/
theorem oldLabelTrace_le (p : Parameters) (h : HeatKernelData p.geometry)
    (n : ℕ) (W : Point → ℝ) :
    oldLabelTrace p h n W ≤
      ((n+1 : ℕ) : ℝ≥0∞) * permutationTrace p h (n+1) W := by
  let F : Equiv.Perm (Fin (n+1)) → ℝ≥0∞ := fun π =>
    ∫⁻ X : Config (n+1), ENNReal.ofReal
      (splitKernel p.geometry h (radius p) (n+1) W p.T⁻¹ X (fun i => X (π i)))
        ∂configLaw p.geometry (n+1)
  have hinj : Function.Injective (SFLean.Full.W.ARM.fixZero n) :=
    Equiv.Perm.viaEmbeddingHom_injective (Fin.succEmb n)
  have hsum : ∑ π : Equiv.Perm (Fin n), F (SFLean.Full.W.ARM.fixZero n π) ≤
      ∑ π, F π := by
    calc
      _ = ∑ π ∈ Finset.univ.image (SFLean.Full.W.ARM.fixZero n), F π :=
        (Finset.sum_image hinj.injOn).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => bot_le)
  have hfacR : ((n+1 : ℕ) : ℝ) * (Nat.factorial (n+1) : ℝ)⁻¹ =
      (Nat.factorial n : ℝ)⁻¹ := by
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  have hfac : ((n+1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((Nat.factorial (n+1) : ℝ)⁻¹) =
      ENNReal.ofReal ((Nat.factorial n : ℝ)⁻¹) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hfacR]
  change ENNReal.ofReal ((Nat.factorial n : ℝ)⁻¹) * _ ≤
    ((n+1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal ((Nat.factorial (n+1) : ℝ)⁻¹) * _)
  rw [← mul_assoc, hfac]
  apply mul_le_mul_right _ _
  exact hsum

theorem oldLabelTrace_eq_fixedTrace (p : Parameters) (h : HeatKernelData p.geometry)
    (n : ℕ) (W : Point → ℝ) :
    oldLabelTrace p h n W =
      ENNReal.ofReal ((Nat.factorial n : ℝ)⁻¹) *
        ∑ π : Equiv.Perm (Fin n), ∫⁻ X : Config (n+1), ENNReal.ofReal
          (splitKernel p.geometry h (radius p) (n+1) W p.T⁻¹ X
            (fixNewPermutation (n+1) (by omega) π X)) ∂configLaw p.geometry (n+1) := by
  simp only [oldLabelTrace, SFLean.Full.W.ARM.fixNew_eq]

/-- The comparison follows from the two spectral identifications for a single
supplied kernel; neither identity is inferred from a path-sum comparison. -/
theorem positivePermutation_of_kernel_traces (p : Parameters)
    (h : HeatKernelData p.geometry)
    (hd : DistinguishedTraceStatement p h (distinguishedPartition p))
    (hs : SymmetricKernelTraceStatement p h) :
    SFLean.Full.Fix2.THM1.PositivePermutationStatementV2 p := by
  intro _ j W f hj hW
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  change distinguishedPartition p (n+1) W ≤
    ((n+1 : ℕ) : ℝ≥0∞) * partition p (n+1) W
  rw [hd (n+1) (by omega) W hW, hs (n+1) W hW]
  convert oldLabelTrace_le p h n W using 1
  · simp only [oldLabelTrace, Nat.add_sub_cancel, SFLean.Full.W.ARM.fixNew_eq]
    congr 1
  · rfl

end SFLean.Full.W.DEDUP12
