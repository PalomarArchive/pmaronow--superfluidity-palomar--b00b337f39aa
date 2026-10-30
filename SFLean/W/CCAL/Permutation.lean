module

public import SFLean.Full.Contrib.CCAL.Kernels
public import SFLean.W.CCAL.Model
public import SFLean.W.ARM.Permutation

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.CCAL
open SFLean.Full.Contrib
open SFLean.Full.Thermal.Energy

/-- The same finite permutation comparison serves every physical geometry. -/
theorem positivePermutation_of_traces (p : Parameters) (h : HeatKernelData p.geometry)
    (hsym : SFLean.Full.Thermal.Energy.SymmetricKernelTraceStatement p h)
    (hdist : SFLean.Full.Thermal.Energy.DistinguishedTraceStatement p h (distinguishedPartition p)) :
    SFLean.Full.Fix2.THM1.PositivePermutationStatementV2 p := by
  intro _ j W f hj hW
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  let F : Equiv.Perm (Fin (n+1)) → ℝ≥0∞ := fun pi =>
    ∫⁻ X : Config (n+1), ENNReal.ofReal
      (splitKernel p.geometry h (radius p) (n+1) W p.T⁻¹ X (fun i => X (pi i)))
      ∂configLaw p.geometry (n+1)
  have hinj : Function.Injective (SFLean.Full.W.ARM.fixZero n) :=
    Equiv.Perm.viaEmbeddingHom_injective (Fin.succEmb n)
  have hsum : ∑ pi : Equiv.Perm (Fin n), F (SFLean.Full.W.ARM.fixZero n pi) ≤ ∑ pi, F pi := by
    calc
      _ = ∑ pi ∈ Finset.univ.image (SFLean.Full.W.ARM.fixZero n), F pi :=
        (Finset.sum_image hinj.injOn).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => bot_le)
  have hfacR : ((n+1 : ℕ) : ℝ)*((Nat.factorial (n+1) : ℝ)⁻¹) = (Nat.factorial n : ℝ)⁻¹ := by
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  have hfac : ((n+1 : ℕ) : ℝ≥0∞)*ENNReal.ofReal ((Nat.factorial (n+1) : ℝ)⁻¹) =
      ENNReal.ofReal ((Nat.factorial n : ℝ)⁻¹) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hfacR]
  unfold PositivePermutationStatement
  rw [hdist (n+1) (by omega) W hW, hsym (n+1) W hW, ← mul_assoc, hfac]
  apply mul_le_mul_right _ _
  convert hsum using 1
  apply Finset.sum_congr rfl
  intro pi _
  simp only [F, SFLean.Full.W.ARM.fixNew_eq]

/-- The same trace jobs also close the literal ACAL permutation contract. -/
theorem torusPositivePermutation_of_common_traces
    (hkernel : ∀ g, SFLean.Full.Fix2.THM1.KernelPositivityStatementV2 g)
    (hsym : CCAL.SymmetricTraceStatement) (hdist : CCAL.DistinguishedTraceStatement) :
    ACAL.PositivePermutationStatement := by
  intro _ _ _ p hp
  obtain ⟨h, hr, _⟩ := hkernel p.geometry hp.1
  exact positivePermutation_of_traces p h (hsym p h hp hr) (hdist p h hp hr) hp

theorem PositivePermutationStatement_holds : CCAL.PositivePermutationStatement := by
  intro hkernel hsym hdist hjet hfk q hq hp
  obtain ⟨h, hr, _⟩ := hkernel hjet hfk (SUPC.region q) (energy_geometry_valid q hq)
  exact positivePermutation_of_traces (CCAL.energyParameters q) h
    (hsym (CCAL.energyParameters q) h hp hr) (hdist (CCAL.energyParameters q) h hp hr) hp

end SFLean.Full.W.CCAL
