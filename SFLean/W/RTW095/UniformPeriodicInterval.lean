module

public import SFLean.Full.Routes.Splits
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Set

namespace SFLean.Full.W.RTW095

lemma residue_interval (K : ℕ) (hK : 1 ≤ K) (N n : ℤ) (w : ZMod K)
    (hlo : N ≤ n) (hhi : n ≤ N + K) (hw : (n : ZMod K) = w) :
    n = N + ((w - (N : ZMod K)).val : ℤ) ∨ n = N + K := by
  let : NeZero K := ⟨by omega⟩
  by_cases he : n = N + K
  · exact Or.inr he
  left
  have hcast : ((n - N : ℤ) : ZMod K) = w - (N : ZMod K) := by
    simp only [Int.cast_sub, hw]
  have hval : ((w - (N : ZMod K)).val : ℤ) = n - N := by
    rw [← hcast, ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

lemma affine_floor_volume (a y : ℝ) (ha : 0 < a) (n : ℤ) :
    (volume : Measure unitInterval) {t | ⌊a * (2 * (t : ℝ) - 1) + y⌋ = n} ≤
      ENNReal.ofReal (1 / (2 * a)) := by
  rw [unitInterval.volume_apply]
  have hs : Subtype.val '' {t : unitInterval | ⌊a * (2 * (t : ℝ) - 1) + y⌋ = n} ⊆
      Icc (((n : ℝ) - y + a) / (2 * a)) (((n : ℝ) + 1 - y + a) / (2 * a)) := by
    rintro z ⟨t, ht, rfl⟩
    have hlo := Int.floor_le (a * (2 * (t : ℝ) - 1) + y)
    have hhi := Int.lt_floor_add_one (a * (2 * (t : ℝ) - 1) + y)
    change ⌊a * (2 * (t : ℝ) - 1) + y⌋ = n at ht
    rw [ht] at hlo hhi
    constructor
    · rw [div_le_iff₀ (by linarith : 0 < 2 * a)]
      nlinarith
    · rw [le_div_iff₀ (by linarith : 0 < 2 * a)]
      nlinarith
  refine (measure_mono hs).trans_eq ?_
  rw [Real.volume_Icc]
  congr 1
  rw [← sub_div]
  congr 1
  ring

theorem UniformPeriodicIntervalStatement_holds :
    SFLean.Full.Routes.UniformPeriodicIntervalStatement := by
  intro K hK a y ha hwidth w
  let N : ℤ := ⌊y - a⌋
  let p : ℤ := N + ((w - (N : ZMod K)).val : ℤ)
  let q : ℤ := N + K
  have hlo (t : unitInterval) : N ≤ ⌊a * (2 * (t : ℝ) - 1) + y⌋ := by
    apply Int.floor_mono
    nlinarith [t.property.1]
  have hhi (t : unitInterval) : ⌊a * (2 * (t : ℝ) - 1) + y⌋ ≤ N + K := by
    calc
      _ ≤ ⌊(y - a) + (K : ℝ)⌋ := Int.floor_mono (by nlinarith [t.property.2])
      _ = _ := Int.floor_add_natCast (y - a) K
  have hs : {t : unitInterval | ((⌊a * (2 * (t : ℝ) - 1) + y⌋ : ℤ) : ZMod K) = w} ⊆
      {t | ⌊a * (2 * (t : ℝ) - 1) + y⌋ = p} ∪
      {t | ⌊a * (2 * (t : ℝ) - 1) + y⌋ = q} := by
    intro t ht
    exact residue_interval K hK N _ w (hlo t) (hhi t) ht
  calc
    _ ≤ (volume : Measure unitInterval)
        ({t | ⌊a * (2 * (t : ℝ) - 1) + y⌋ = p} ∪
          {t | ⌊a * (2 * (t : ℝ) - 1) + y⌋ = q}) := measure_mono hs
    _ ≤ (volume : Measure unitInterval) {t | ⌊a * (2 * (t : ℝ) - 1) + y⌋ = p} +
        (volume : Measure unitInterval) {t | ⌊a * (2 * (t : ℝ) - 1) + y⌋ = q} :=
      measure_union_le _ _
    _ ≤ ENNReal.ofReal (1 / (2 * a)) + ENNReal.ofReal (1 / (2 * a)) :=
      add_le_add (affine_floor_volume a y ha p) (affine_floor_volume a y ha q)
    _ = ENNReal.ofReal (2 / (2 * a)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end SFLean.Full.W.RTW095
