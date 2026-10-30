module

public import SFLean.Full.Contrib.ARM.Dict
public import Mathlib.GroupTheory.Perm.ViaEmbedding

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.ARM
open SFLean.Full.Contrib.ARM SFLean.Full.Thermal.Energy

def fixZero (n : ℕ) (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  π.viaEmbedding (Fin.succEmb n)

theorem fixZero_zero (n : ℕ) (π : Equiv.Perm (Fin n)) : fixZero n π 0 = 0 := by
  apply Equiv.Perm.viaEmbedding_apply_of_notMem
  rintro ⟨i, hi⟩
  exact Fin.succ_ne_zero i hi

theorem fixZero_succ (n : ℕ) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    fixZero n π i.succ = (π i).succ := Equiv.Perm.viaEmbedding_apply _ _ _

theorem fixNew_eq (n : ℕ) (π : Equiv.Perm (Fin n)) (X : Config (n+1)) :
    fixNewPermutation (n+1) (by omega) π X = fun i => X (fixZero n π i) := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [fixNewPermutation, fixZero_zero]
  · rw [fixZero_succ]
    simp [fixNewPermutation]
    exact congrArg X (Fin.ext rfl)

theorem PermutationSubsumStatement_holds :
    SFLean.Full.Contrib.ARM.PermutationSubsumStatement := by
  intro q n
  let F : Equiv.Perm (Fin (n+1)) → ℝ≥0∞ := fun π =>
    ∫⁻ X : Config (n+1), ENNReal.ofReal
      (splitKernel (.torus (SFLean.Full.Contrib.SUPT.length q))
        (zeroKernel (SFLean.Full.Contrib.SUPT.length q)) (radius (energyParameters q))
        (n+1) (fun _ => 0) q.T.val⁻¹ X (fun i => X (π i)))
      ∂configLaw (.torus (SFLean.Full.Contrib.SUPT.length q)) (n+1)
  have hinj : Function.Injective (fixZero n) :=
    Equiv.Perm.viaEmbeddingHom_injective (Fin.succEmb n)
  have hsum : ∑ π : Equiv.Perm (Fin n), F (fixZero n π) ≤ ∑ π, F π := by
    calc
      _ = ∑ π ∈ Finset.univ.image (fixZero n), F π := (Finset.sum_image hinj.injOn).symm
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
  simp only [F, fixNew_eq]

end SFLean.Full.W.ARM
