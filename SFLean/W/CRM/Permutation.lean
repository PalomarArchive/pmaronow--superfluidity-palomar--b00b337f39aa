module

public import SFLean.Full.Contrib.CRM.Model
public import SFLean.W.ARM.Permutation

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.CRM
open SFLean.Full.Contrib.CRM SFLean.Full.Thermal.Energy

theorem PermutationSubsumStatement_holds :
    SFLean.Full.Contrib.CRM.PermutationSubsumStatement := by
  intro p n
  let F : Equiv.Perm (Fin (n+1)) → ℝ≥0∞ := fun π =>
    ∫⁻ X : Config (n+1), ENNReal.ofReal
      (splitKernel p.geometry (zeroKernel p.geometry) (radius p)
        (n+1) (fun _ => 0) p.T⁻¹ X (fun i => X (π i))) ∂configLaw p.geometry (n+1)
  have hinj : Function.Injective (SFLean.Full.W.ARM.fixZero n) :=
    Equiv.Perm.viaEmbeddingHom_injective (Fin.succEmb n)
  have hsum : ∑ π : Equiv.Perm (Fin n), F (SFLean.Full.W.ARM.fixZero n π) ≤ ∑ π, F π := by
    calc
      _ = ∑ π ∈ Finset.univ.image (SFLean.Full.W.ARM.fixZero n), F π :=
        (Finset.sum_image hinj.injOn).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => bot_le)
  have hfacR : ((n+1 : ℕ) : ℝ) * ((Nat.factorial (n+1) : ℝ)⁻¹) =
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
  convert hsum using 1
  apply Finset.sum_congr rfl
  intro π _
  simp only [F, SFLean.Full.W.ARM.fixNew_eq]

end SFLean.Full.W.CRM
