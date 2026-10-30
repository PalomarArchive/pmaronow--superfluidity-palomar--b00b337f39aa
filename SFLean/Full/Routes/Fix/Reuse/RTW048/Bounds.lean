module

-- Reused proof work from RTW048.
public import SFLean.Full.Routes.Fix.Reuse.RTW048.ListCalculus
public import OAI.Analysis.HardSphere.Paths.NearPotential
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open scoped BigOperators
namespace SFLean.Full.Routes.Fix.Reuse.RTW048
open SFLean.Full.Routes

@[simp] theorem perturb_at_zero (n : ℕ) (ω : Noise) (j : Fin 2) :
    perturb n ω j 0 = 0 := by simp [perturb, position]

@[simp] theorem perturb_at_end (n : ℕ) (ω : Noise) (j : Fin 2) :
    perturb n ω j n = 0 := by simp [perturb, position]

theorem perturb_bound (n : ℕ) (ω : Noise) (j : Fin 2) (s : ℕ) :
    |(perturb n ω j s : ℝ)| ≤ (min s (n-s) : ℕ) / 16 + 1 := by
  have hp := OAI.HardSphere.DyadicSkeleton.position_abs_le ω j (min s (n-s))
  change |position ω j (min s (n-s))| ≤ ((min s (n-s) : ℕ) : ℝ) / 2 at hp
  have hlo := Int.floor_le (position ω j (min s (n-s)) / 8)
  have hhi := Int.lt_floor_add_one (position ω j (min s (n-s)) / 8)
  rw [abs_le] at hp ⊢
  unfold perturb
  constructor <;> linarith

theorem sum_indices (n : ℕ) :
    (∑ s ∈ Finset.range n, (s : ℝ)) = (n : ℝ) * ((n : ℝ)-1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem sum_fold_le (n : ℕ) :
    (∑ s ∈ Finset.range n, ((min s (n-s) : ℕ) : ℝ)) ≤ (n : ℝ)^2 / 4 := by
  let a := (n+1)/2
  let b := n-a
  have hab : a+b = n := by dsimp [a, b]; omega
  have hba : b ≤ a ∧ a ≤ b+1 := by dsimp [a, b]; omega
  have he : (∑ s ∈ Finset.range n, ((min s (n-s) : ℕ) : ℝ)) =
      (∑ s ∈ Finset.range a, (s : ℝ)) +
        ∑ s ∈ Finset.range b, ((b : ℝ) - s) := by
    rw [show Finset.range n = Finset.range (a+b) by rw [hab], Finset.sum_range_add]
    congr 1
    · apply Finset.sum_congr rfl
      intro s hs
      have hs' := Finset.mem_range.mp hs
      have hm : min s (n-s) = s := by dsimp [a, b] at *; omega
      rw [hm]
    · apply Finset.sum_congr rfl
      intro s hs
      have hs' := Finset.mem_range.mp hs
      have hm : min (a+s) (n-(a+s)) = b-s := by dsimp [a, b] at *; omega
      rw [hm, Nat.cast_sub (by omega)]
  rw [he, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, sum_indices, sum_indices]
  have hab' : (a : ℝ) + b = n := by exact_mod_cast hab
  rcases (show a = b ∨ a = b+1 by omega) with h | h
  · have h' : (a : ℝ) = b := by exact_mod_cast h
    nlinarith
  · have h' : (a : ℝ) = b+1 := by exact_mod_cast h
    nlinarith

theorem sum_perturb_bound (n : ℕ) (ω : Noise) (j : Fin 2) :
    |∑ s ∈ Finset.range n, (perturb n ω j s : ℝ)| ≤ (n : ℝ)^2/64 + n := by
  calc
    _ ≤ ∑ s ∈ Finset.range n, |(perturb n ω j s : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ Finset.range n, (((min s (n-s) : ℕ) : ℝ) / 16 + 1) :=
      Finset.sum_le_sum fun s _ => perturb_bound n ω j s
    _ = (∑ s ∈ Finset.range n, ((min s (n-s) : ℕ) : ℝ)) / 16 + n := by
      simp [Finset.sum_add_distrib, Finset.sum_div]
    _ ≤ (n : ℝ)^2/64 + n := by linarith [sum_fold_le n]

end SFLean.Full.Routes.Fix.Reuse.RTW048
