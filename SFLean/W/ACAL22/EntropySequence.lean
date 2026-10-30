module

public import Mathlib.Tactic

@[expose] public section

namespace SFLean.Full.W.ACAL22

/-- Discrete concavity and a zero initial value control adjacent mean values. -/
theorem entropySequence_step (s : ℕ → ℝ) (J : ℕ) (hzero : s 0 = 0)
    (hconcave : ∀ m, 1 ≤ m → m < J → s (m+1) + s (m-1) ≤ 2*s m)
    (n : ℕ) (hn : n < J) :
    (n : ℝ)*s (n+1) ≤ (n+1 : ℝ)*s n := by
  induction n with
  | zero => simp [hzero]
  | succ n ih =>
    have hprev := ih (by omega)
    have hcur := hconcave (n+1) (by omega) hn
    have hscaled := mul_le_mul_of_nonneg_left hcur
      (show 0 ≤ (n+1 : ℝ) by positivity)
    simp only [Nat.add_sub_cancel] at hscaled
    push_cast at hprev hscaled ⊢
    nlinarith

/-- The entropy per coordinate decreases along a finite concave sequence. -/
theorem entropySequence_perParticle (s : ℕ → ℝ) (J : ℕ) (hzero : s 0 = 0)
    (hconcave : ∀ m, 1 ≤ m → m < J → s (m+1) + s (m-1) ≤ 2*s m)
    (i : ℕ) (hi : 0 < i) (hiJ : i ≤ J) :
    (i : ℝ)*s J ≤ (J : ℝ)*s i := by
  have hgeneral : ∀ n, i ≤ n → n ≤ J → (i : ℝ)*s n ≤ (n : ℝ)*s i := by
    intro n hin
    induction n, hin using Nat.le_induction with
    | base => intro _; exact le_refl _
    | succ n hin ih =>
      intro hn
      have hp := ih (by omega)
      have hs := entropySequence_step s J hzero hconcave n (by omega)
      have hs' := mul_le_mul_of_nonneg_left hs (show 0 ≤ (i : ℝ) by positivity)
      have hp' := mul_le_mul_of_nonneg_left hp (show 0 ≤ (n+1 : ℝ) by positivity)
      have hnpos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le hi hin)
      push_cast at hs' hp' ⊢
      nlinarith
  exact hgeneral J hiJ le_rfl

end SFLean.Full.W.ACAL22
