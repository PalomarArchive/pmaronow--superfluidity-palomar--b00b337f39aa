module

public import SFLean.Full.Area.SeriesNodes
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace SFLean.Full.W.ARW047
open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem meshTime_val (m k : ℕ) (hk : k ≤ 2 ^ m) :
    (meshTime m k).val = (k : ℝ) / (2 : ℝ) ^ m := by
  apply min_eq_right
  apply (div_le_one (by positivity : (0 : ℝ) < 2 ^ m)).2
  exact_mod_cast hk

def hat (a x : ℝ) : ℝ := max 0 (1 - |x - a|)

theorem hat_left (a x : ℝ) (h : x ≤ a - 1) : hat a x = 0 := by
  rw [hat, abs_of_nonpos (by linarith), max_eq_left (by linarith)]

theorem hat_rising (a x : ℝ) (h₁ : a - 1 ≤ x) (h₂ : x ≤ a) :
    hat a x = 1 + x - a := by
  rw [hat, abs_of_nonpos (by linarith), max_eq_right (by linarith)]
  ring

theorem hat_falling (a x : ℝ) (h₁ : a ≤ x) (h₂ : x ≤ a + 1) :
    hat a x = 1 - x + a := by
  rw [hat, abs_of_nonneg (by linarith), max_eq_right (by linarith)]
  ring

theorem hat_right (a x : ℝ) (h : a + 1 ≤ x) : hat a x = 0 := by
  rw [hat, abs_of_nonneg (by linarith), max_eq_left (by linarith)]

theorem hat_unit_midpoint (a q : ℕ) (x y : ℝ)
    (hx : (q : ℝ) ≤ x) (hxy : x ≤ y) (hy : y ≤ (q : ℝ) + 1) :
    hat ((a : ℝ) + 1) ((x + y) / 2) =
      (hat ((a : ℝ) + 1) x + hat ((a : ℝ) + 1) y) / 2 := by
  rcases lt_trichotomy q a with h | rfl | h
  · have hqa : (q : ℝ) + 1 ≤ a := by exact_mod_cast h
    rw [hat_left _ _ (by linarith), hat_left _ _ (by linarith),
      hat_left _ _ (by linarith)]
    norm_num
  · rw [hat_rising _ _ (by linarith) (by linarith),
      hat_rising _ _ (by linarith) (by linarith),
      hat_rising _ _ (by linarith) (by linarith)]
    ring
  · by_cases hq : q = a + 1
    · have hqa : (q : ℝ) = (a : ℝ) + 1 := by exact_mod_cast hq
      rw [hat_falling _ _ (by linarith) (by linarith),
        hat_falling _ _ (by linarith) (by linarith),
        hat_falling _ _ (by linarith) (by linarith)]
      ring
    · have hqa : (a : ℝ) + 2 ≤ q := by exact_mod_cast (by omega : a + 2 ≤ q)
      rw [hat_right _ _ (by linarith), hat_right _ _ (by linarith),
        hat_right _ _ (by linarith)]
      norm_num

theorem hat_even (a b : ℕ) : hat (2 * (b : ℝ) + 1) (2 * (a : ℝ)) = 0 := by
  rcases le_or_gt a b with h | h
  · have hab : (a : ℝ) ≤ b := by exact_mod_cast h
    exact hat_left _ _ (by linarith)
  · have hab : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
    exact hat_right _ _ (by linarith)

theorem dyadic_scale (n m : ℕ) (x : ℝ) (h : m ≤ n) :
    (2 : ℝ) ^ n * (x / (2 : ℝ) ^ m) = (2 : ℝ) ^ (n - m) * x := by
  have hp : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - m) * (2 : ℝ) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel h]
  rw [hp]
  field_simp

theorem dyadic_contract (n m : ℕ) (x : ℝ) (h : n ≤ m) :
    (2 : ℝ) ^ n * (x / (2 : ℝ) ^ m) = x / (2 : ℝ) ^ (m - n) := by
  have hp : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - n) * (2 : ℝ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel h]
  rw [hp]
  field_simp

theorem hat_fraction_midpoint (a k D : ℕ) (hD : 0 < D) :
    hat ((a : ℝ) + 1) ((2 * (k : ℝ) + 1) / ((D : ℝ) * 2)) =
      (hat ((a : ℝ) + 1) ((k : ℝ) / D) +
        hat ((a : ℝ) + 1) (((k : ℝ) + 1) / D)) / 2 := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hleft : (k / D : ℕ) * D ≤ k := Nat.div_mul_le_self k D
  have hright : k + 1 ≤ D * (k / D + 1) := Nat.lt_mul_div_succ k hD
  have hx : (k / D : ℕ) ≤ (k : ℝ) / D := by
    apply (le_div_iff₀ hDr).2
    exact_mod_cast hleft
  have hy : ((k : ℝ) + 1) / D ≤ (k / D : ℕ) + 1 := by
    apply (div_le_iff₀ hDr).2
    have hr : (k : ℝ) + 1 ≤ (D : ℝ) * ((k / D : ℕ) + 1) := by
      exact_mod_cast hright
    nlinarith
  convert hat_unit_midpoint a (k / D) ((k : ℝ) / D) (((k : ℝ) + 1) / D)
    hx ((div_le_div_iff_of_pos_right hDr).2 (by linarith)) hy using 1
  congr 1
  ring

theorem tent_grid_zero (n m : ℕ) (j : Fin (2 ^ n)) (k : ℕ)
    (hm : m ≤ n) (hk : k ≤ 2 ^ m) : tent n j (meshTime m k).val = 0 := by
  change hat (2 * (j : ℝ) + 1) ((2 : ℝ) ^ (n + 1) * (meshTime m k).val) = 0
  rw [meshTime_val m k hk, pow_succ]
  have hscale : (2 : ℝ) ^ n * 2 * ((k : ℝ) / (2 : ℝ) ^ m) =
      2 * ((2 ^ (n - m) * k : ℕ) : ℝ) := by
    push_cast
    calc
      _ = 2 * ((2 : ℝ) ^ n * ((k : ℝ) / (2 : ℝ) ^ m)) := by ring
      _ = _ := by rw [dyadic_scale n m _ hm]
  rw [hscale]
  exact hat_even _ _

theorem tent_midpoint_peak (m : ℕ) (j k : Fin (2 ^ m)) :
    tent m j (midpointTime m k.val).val = if j = k then 1 else 0 := by
  have hk : 2 * k.val + 1 ≤ 2 ^ (m + 1) := by
    rw [pow_succ]
    have := k.isLt
    omega
  change hat (2 * (j : ℝ) + 1)
    ((2 : ℝ) ^ (m + 1) * (meshTime (m + 1) (2 * k.val + 1)).val) = _
  rw [meshTime_val _ _ hk, dyadic_scale _ _ _ le_rfl]
  simp only [Nat.sub_self, pow_zero, one_mul, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one]
  split_ifs with h
  · subst j
    simp [hat]
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hj | hj
    · have h : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
      exact hat_right _ _ (by linarith)
    · have h : (k : ℝ) + 1 ≤ j := by exact_mod_cast hj
      exact hat_left _ _ (by linarith)

theorem tent_midpoint_lower (n m : ℕ) (j : Fin (2 ^ n)) (k : Fin (2 ^ m))
    (hn : n < m) :
    tent n j (midpointTime m k.val).val =
      (tent n j (meshTime m k.val).val + tent n j (meshTime m (k.val + 1)).val) / 2 := by
  have hk : k.val + 1 ≤ 2 ^ m := k.isLt
  have hmid : 2 * k.val + 1 ≤ 2 ^ (m + 1) := by rw [pow_succ]; omega
  change hat (2 * (j : ℝ) + 1)
      ((2 : ℝ) ^ (n + 1) * (meshTime (m + 1) (2 * k.val + 1)).val) =
    (hat (2 * (j : ℝ) + 1) ((2 : ℝ) ^ (n + 1) * (meshTime m k.val).val) +
      hat (2 * (j : ℝ) + 1) ((2 : ℝ) ^ (n + 1) * (meshTime m (k.val + 1)).val)) / 2
  rw [meshTime_val _ _ hmid, meshTime_val _ _ (by omega), meshTime_val _ _ hk,
    dyadic_contract _ _ _ (by omega), dyadic_contract _ _ _ (by omega),
    dyadic_contract _ _ _ (by omega)]
  rw [show m + 1 - (n + 1) = (m - (n + 1)) + 1 by omega, pow_succ]
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, Nat.cast_pow] using
    hat_fraction_midpoint (2 * j.val) k.val (2 ^ (m - (n + 1))) (by positivity)

end SFLean.Full.W.ARW047
