module

public import SFLean.Full.Normal.InsertionAssembly

@[expose] public section

/-! Retaining the positive terms fixing the inserted particle gives the factor n+1. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Normal
open SFLean.Full.Operators

def fixFirst {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun i => (σ i).succ)
  invFun := Fin.cases 0 (fun i => (σ.symm i).succ)
  left_inv := by intro i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv := by intro i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem fixFirst_injective (n : ℕ) : Function.Injective (@fixFirst n) := by
  intro σ τ h
  apply Equiv.ext
  intro i
  have hi := congrArg (fun π : Equiv.Perm (Fin (n + 1)) => π i.succ) h
  simpa only [fixFirst, Equiv.coe_fn_mk, Fin.cases_succ, Fin.succ_inj] using hi

theorem fixFirst_permute {n : ℕ} {L : Length} (σ : Equiv.Perm (Fin n))
    (Z : Configuration (n + 1) L) : torusPermute (fixFirst σ) Z = oldPermute σ Z := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [torusPermute, fixFirst, oldPermute]

def PositivePermutationSumStatement : Prop :=
  ∀ (n : ℕ) (F : Equiv.Perm (Fin (n + 1)) → ℝ≥0∞),
    (∑ σ : Equiv.Perm (Fin n), F (fixFirst σ)) ≤ ∑ τ, F τ

theorem positive_permutation_sum : PositivePermutationSumStatement := by
  intro n F
  classical
  calc
    (∑ σ : Equiv.Perm (Fin n), F (fixFirst σ)) =
        ∑ τ ∈ Finset.univ.image (@fixFirst n), F τ := by
      rw [Finset.sum_image (fixFirst_injective n).injOn]
    _ ≤ ∑ τ : Equiv.Perm (Fin (n + 1)), F τ :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem factorial_coefficient (n : ℕ) :
    (n.factorial : ℝ≥0∞)⁻¹ = ((n + 1 : ℕ) : ℝ≥0∞) * ((n + 1).factorial : ℝ≥0∞)⁻¹ := by
  have hn : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  have ht := ENNReal.natCast_ne_top (n + 1)
  rw [Nat.factorial_succ, Nat.cast_mul, ENNReal.mul_inv (Or.inl hn) (Or.inl ht),
    ← mul_assoc, ENNReal.mul_inv_cancel hn ht, one_mul]

/-- Step 5, P:1723–1727: comparison of the actual positive heat traces.
The two kernel/trace identifications are explicit hypotheses. -/
theorem positive_permutation_comparison : PositivePermutationComparisonStatement := by
  intro hfull hdist htrace n L a β ha hβ hne
  let t : Defs.Paths.Duration := ⟨β, hβ⟩
  let F : Equiv.Perm (Fin (n + 1)) → ℝ≥0∞ := fun τ =>
    ∫⁻ Z in torusAllowed (n + 1) L a,
      Defs.Paths.killedKernel (n + 1) L a t Z (torusPermute τ Z) ∂torusLaw (n + 1) L
  have hsub := positive_permutation_sum n F
  have he : distinguishedHeat n L a β ≤
      ((n + 1 : ℕ) : ℝ≥0∞) * canonicalHeat (n + 1) L a β := by
    calc
      distinguishedHeat n L a β = (n.factorial : ℝ≥0∞)⁻¹ *
          ∑ σ : Equiv.Perm (Fin n), F (fixFirst σ) := by
        rw [hdist n L a t ha hne]
        simp only [F, fixFirst_permute]
      _ ≤ (n.factorial : ℝ≥0∞)⁻¹ * ∑ τ, F τ := mul_le_mul_right hsub _
      _ = ((n + 1 : ℕ) : ℝ≥0∞) * canonicalHeat (n + 1) L a β := by
        rw [hfull (n + 1) (Nat.succ_pos _) L a t ha hne, ← mul_assoc, ← factorial_coefficient]
  have hf := (canonical_trace htrace (n + 1) L a β ha hβ hne).2
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hf) he
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, canonicalZ] using hr

end SFLean.Full.Normal
