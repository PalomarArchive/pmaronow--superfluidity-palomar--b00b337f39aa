module

public import SFLean.Full.Operators.Heat
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Function Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX122

theorem heat_finite_of_power_bound (e : ℕ → ℝ) (he : Monotone e)
    {d : ℕ} (hd : 0 < d) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ n : ℕ, 0 < n → (n : ℝ) ^ 2 / C ≤ e (n ^ d))
    {t : ℝ} (ht : 0 < t) :
    (∑' k : ℕ, ENNReal.ofReal (Real.exp (-t * e k))) ≠ ⊤ := by
  let u := fun n : ℕ => (n + 1) ^ d
  let a := t / C
  have ha : 0 < a := div_pos ht hC
  have hu : StrictMono u := by
    intro m n hmn
    exact Nat.pow_lt_pow_left (Nat.add_lt_add_right hmn 1) hd.ne'
  have hf : Antitone (fun k => ENNReal.ofReal (Real.exp (-t * e k))) := by
    intro m n hmn
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (he hmn) (neg_nonpos.mpr ht.le)
  have hshift : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ d *
      Real.exp (-a * ((n : ℝ) + 1))) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul d ha)
  have hs := (hshift.mul_left ((2 : ℝ) ^ d)).tsum_ofReal_ne_top
  have hdecay (k : ℕ) : Real.exp (-t * e (u k)) ≤ Real.exp (-a * ((k : ℝ) + 1)) := by
    have hb := hbound (k + 1) (Nat.succ_pos k)
    have hx : 1 ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hle : ((k : ℝ) + 1) / C ≤ e (u k) := by
      calc
        _ ≤ ((k : ℝ) + 1) ^ 2 / C := by
          apply div_le_div_of_nonneg_right _ hC.le
          nlinarith
        _ ≤ _ := by simpa only [Nat.cast_add, Nat.cast_one] using hb
    apply Real.exp_le_exp.mpr
    calc
      -t * e (u k) ≤ -t * (((k : ℝ) + 1) / C) :=
        mul_le_mul_of_nonpos_left hle (neg_nonpos.mpr ht.le)
      _ = -a * ((k : ℝ) + 1) := by dsimp [a]; ring
  have hdiff (k : ℕ) : ((u (k + 1) - u k : ℕ) : ℝ) ≤
      (2 : ℝ) ^ d * ((k : ℝ) + 1) ^ d := by
    calc
      _ ≤ (u (k + 1) : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
      _ = ((k : ℝ) + 2) ^ d := by simp [u]; congr 1 <;> ring
      _ ≤ (2 * ((k : ℝ) + 1)) ^ d := by gcongr <;> linarith [Nat.cast_nonneg (α := ℝ) k]
      _ = _ := mul_pow _ _ _
  have hmajor : (∑' k : ℕ, ((u (k + 1) - u k : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal (Real.exp (-t * e (u k)))) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hs
    apply ENNReal.tsum_le_tsum
    intro k
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ((2 : ℝ) ^ d * ((k : ℝ) + 1) ^ d) *
          Real.exp (-a * ((k : ℝ) + 1)) :=
        mul_le_mul (hdiff k) (hdecay k) (Real.exp_nonneg _) (by positivity)
      _ = _ := by ring
  have hsch : (∑' k : ℕ, ENNReal.ofReal (Real.exp (-t * e k))) ≤
      (∑ k ∈ Finset.range (u 0), ENNReal.ofReal (Real.exp (-t * e k))) +
      ∑' k : ℕ, ((u (k + 1) : ℝ≥0∞) - (u k : ℝ≥0∞)) *
        ENNReal.ofReal (Real.exp (-t * e (u k))) :=
    ENNReal.le_tsum_schlomilch (fun {_ _} _ hmn => hf hmn)
      (fun n => pow_pos (Nat.succ_pos n) _) hu
  have hcast (k : ℕ) : ((u (k + 1) - u k : ℕ) : ℝ≥0∞) =
      (u (k + 1) : ℝ≥0∞) - (u k : ℝ≥0∞) := by simp
  simp_rw [← hcast] at hsch
  exact ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.ofReal_ne_top), hmajor⟩) hsch

end SFLean.Full.W.MGX122
