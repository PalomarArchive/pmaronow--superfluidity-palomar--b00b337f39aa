module

public import SFLean.W.RESID309.Minmax
public import Mathlib.Analysis.PSeries

@[expose] public section

noncomputable section
open Set
open scoped BigOperators ENNReal

namespace SFLean.Full.W.RESID309
open SFLean.Full.Operators

/-- Polynomial lower bounds suffice even when some variational levels are infinite. -/
theorem heat_finite_of_extended_power_bound (e : ℕ → EReal) (he : Monotone e)
    (he0 : (0 : EReal) ≤ e 0) {d : ℕ} (hd : 0 < d) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ n : ℕ, 0 < n → (((n : ℝ) ^ 2 / C : ℝ) : EReal) ≤ e (n ^ d))
    {t : ℝ} (ht : 0 < t) : (∑' k : ℕ, heatWeight t (e k)) ≠ ⊤ := by
  let u := fun n : ℕ => (n + 1) ^ d
  let a := t / C
  have ha : 0 < a := div_pos ht hC
  have hu : StrictMono u := by
    intro m n hmn
    exact Nat.pow_lt_pow_left (Nat.add_lt_add_right hmn 1) hd.ne'
  have hf : Antitone (fun k => heatWeight t (e k)) :=
    (OPW038.heatWeight_antitone t ht.le).comp_monotone he
  have hshift : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ d *
      Real.exp (-a * ((n : ℝ) + 1))) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul d ha)
  have hs := (hshift.mul_left ((2 : ℝ) ^ d)).tsum_ofReal_ne_top
  have hdecay (k : ℕ) : heatWeight t (e (u k)) ≤
      ENNReal.ofReal (Real.exp (-a * ((k : ℝ) + 1))) := by
    have hb := hbound (k + 1) (Nat.succ_pos k)
    have hx : 1 ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hle : (((((k : ℝ) + 1) / C) : ℝ) : EReal) ≤ e (u k) := by
      apply le_trans (b := ((((k : ℝ) + 1) ^ 2 / C : ℝ) : EReal))
      · apply EReal.coe_le_coe_iff.mpr
        apply div_le_div_of_nonneg_right _ hC.le
        nlinarith
      · simpa only [Nat.cast_add, Nat.cast_one] using hb
    convert OPW037.heatWeight_le_of_coe_le ht.le hle using 1
    congr 2
    dsimp [a]
    ring
  have hdiff (k : ℕ) : ((u (k + 1) - u k : ℕ) : ℝ) ≤
      (2 : ℝ) ^ d * ((k : ℝ) + 1) ^ d := by
    calc
      _ ≤ (u (k + 1) : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
      _ = ((k : ℝ) + 2) ^ d := by
        simp [u]
        congr 1
        ring
      _ ≤ (2 * ((k : ℝ) + 1)) ^ d := by
        gcongr
        linarith [Nat.cast_nonneg (α := ℝ) k]
      _ = _ := mul_pow _ _ _
  have hmajor : (∑' k : ℕ, ((u (k + 1) - u k : ℕ) : ℝ≥0∞) *
      heatWeight t (e (u k))) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hs
    apply ENNReal.tsum_le_tsum
    intro k
    calc
      _ ≤ ((u (k + 1) - u k : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal (Real.exp (-a * ((k : ℝ) + 1))) :=
        mul_le_mul le_rfl (hdecay k) zero_le zero_le
      _ ≤ _ := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        nlinarith [mul_le_mul_of_nonneg_right (hdiff k)
          (Real.exp_nonneg (-a * ((k : ℝ) + 1)))]
  have hsch : (∑' k : ℕ, heatWeight t (e k)) ≤
      (∑ k ∈ Finset.range (u 0), heatWeight t (e k)) +
      ∑' k : ℕ, ((u (k + 1) : ℝ≥0∞) - (u k : ℝ≥0∞)) *
        heatWeight t (e (u k)) :=
    ENNReal.le_tsum_schlomilch (fun {_ _} _ hmn => hf hmn)
      (fun n => pow_pos (Nat.succ_pos n) _) hu
  have hcast (k : ℕ) : ((u (k + 1) - u k : ℕ) : ℝ≥0∞) =
      (u (k + 1) : ℝ≥0∞) - (u k : ℝ≥0∞) := by simp
  simp_rw [← hcast] at hsch
  have hfinite (k : ℕ) : heatWeight t (e k) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (OPW037.heatWeight_le_of_coe_le ht.le (he0.trans (he (Nat.zero_le k))))
  exact ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.sum_ne_top.mpr (fun k _ => hfinite k), hmajor⟩) hsch

theorem heatSum_finite_of_coordinates {J H : Type*}
    [NormedAddCommGroup J] [NormedSpace ℂ J]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (s : J →ₗ[ℂ] H) (D : Set J) (q : J → ℝ)
    (hi : Set.InjOn s D) (hq : ∀ z ∈ D, 0 ≤ q z)
    {d : ℕ} (hd : 0 < d) {C : ℝ} (hC : 0 < C)
    (hF : ∀ n : ℕ, 0 < n → ∃ F : J →ₗ[ℂ] (Fin (n ^ d) → ℂ),
      ∀ z ∈ D, F z = 0 → (n : ℝ) ^ 2 / C * ‖s z‖ ^ 2 ≤ q z)
    {t : ℝ} (ht : 0 < t) : heatSum s D q t ≠ ⊤ := by
  apply heat_finite_of_extended_power_bound _ (minmax_monotone s D q)
    (minmax_nonneg s D q hi hq 0) hd hC _ ht
  intro n hn
  obtain ⟨F, hF⟩ := hF n hn
  exact OPW043.minmax_ge_of_finite_coordinates s D q (n ^ d) ((n : ℝ) ^ 2 / C) F hi hF

end SFLean.Full.W.RESID309
