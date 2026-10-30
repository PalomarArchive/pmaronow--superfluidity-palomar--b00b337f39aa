module

public import SFLean.Full.Defs.Paths.AreaNodes
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open MeasureTheory
open SFLean.Full.Defs.Paths

namespace SFLean.Full.W.PATH001

theorem meshTime_val (m k : ℕ) (hk : k ≤ 2 ^ m) :
    (meshTime m k).val = (k : ℝ) / (2 : ℝ) ^ m := by
  apply min_eq_right
  apply (div_le_one (by positivity : 0 < (2 : ℝ) ^ m)).2
  exact_mod_cast hk

theorem midpointTime_val (m : ℕ) (k : Fin (2 ^ m)) :
    (midpointTime m k.val).val = ((k : ℝ) + 1 / 2) / (2 : ℝ) ^ m := by
  rw [midpointTime, meshTime_val]
  · push_cast
    rw [pow_succ]
    field_simp
  · rw [pow_succ]
    omega

theorem midpointTime_average (m : ℕ) (k : Fin (2 ^ m)) :
    (midpointTime m k.val).val =
      ((meshTime m k.val).val + (meshTime m (k.val + 1)).val) / 2 := by
  rw [midpointTime_val, meshTime_val m k.val (by omega),
    meshTime_val m (k.val + 1) (by omega)]
  push_cast
  ring

theorem meshTime_le_midpoint (m : ℕ) (k : Fin (2 ^ m)) :
    (meshTime m k.val).val ≤ (midpointTime m k.val).val := by
  rw [meshTime_val m k.val (by omega), midpointTime_val]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem midpoint_le_meshTime (m : ℕ) (k : Fin (2 ^ m)) :
    (midpointTime m k.val).val ≤ (meshTime m (k.val + 1)).val := by
  rw [meshTime_val m (k.val + 1) (by omega), midpointTime_val]
  push_cast
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem coarse_outside (m : ℕ) (j : Fin (2 ^ m + 1)) (k : Fin (2 ^ m)) :
    (meshTime m j.val).val ≤ (meshTime m k.val).val ∨
      (meshTime m (k.val + 1)).val ≤ (meshTime m j.val).val := by
  rw [meshTime_val m j.val (by omega), meshTime_val m k.val (by omega),
    meshTime_val m (k.val + 1) (by omega)]
  rcases le_or_gt j.val k.val with h | h
  · exact Or.inl (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity))
  · exact Or.inr (div_le_div_of_nonneg_right (by exact_mod_cast (show k.val + 1 ≤ j.val by omega)) (by positivity))

theorem midpoint_outside (m : ℕ) (j k : Fin (2 ^ m)) (hjk : j ≠ k) :
    (midpointTime m j.val).val ≤ (meshTime m k.val).val ∨
      (meshTime m (k.val + 1)).val ≤ (midpointTime m j.val).val := by
  rw [midpointTime_val, meshTime_val m k.val (by omega),
    meshTime_val m (k.val + 1) (by omega)]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with h | h
  · left
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show j.val + 1 ≤ k.val by omega)
    linarith
  · right
    apply div_le_div_of_nonneg_right _ (by positivity)
    push_cast
    have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (show k.val + 1 ≤ j.val by omega)
    linarith

theorem meshTime_gap (m : ℕ) (k : Fin (2 ^ m)) :
    (meshTime m (k.val + 1)).val - (meshTime m k.val).val =
      1 / (2 : ℝ) ^ m := by
  rw [meshTime_val m k.val (by omega), meshTime_val m (k.val + 1) (by omega)]
  push_cast
  ring

end SFLean.Full.W.PATH001
