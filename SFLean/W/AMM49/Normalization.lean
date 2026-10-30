module

public import SFLean.W.AMM49.Geometry

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped BigOperators

namespace SFLean.Full.W.AMM49
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab

theorem log_sub_le_abs_sub {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Real.log a - Real.log b ≤ |a-b| := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb
  by_cases hab : a ≤ b
  · have h := Real.log_le_log ha0 hab
    linarith [abs_nonneg (a-b)]
  · have h := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
    rw [Real.log_div ha0.ne' hb0.ne'] at h
    have hn : 0 ≤ a/b-1 := sub_nonneg.mpr ((one_le_div hb0).mpr (le_of_not_ge hab))
    have hm := le_mul_of_one_le_right hn hb
    have he : (a/b-1)*b = a-b := by field_simp
    rw [he] at hm
    exact h.trans (hm.trans (le_abs_self _))

theorem log_abs_sub_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |Real.log a-Real.log b| ≤ |a-b| := by
  apply abs_sub_le_iff.mpr
  exact ⟨log_sub_le_abs_sub ha hb, by simpa [abs_sub_comm] using log_sub_le_abs_sub hb ha⟩

theorem cutoff_sq_lipschitz (g : Geometry) (A : Finset Site) (hA : A.Nonempty) (n : ℕ) :
    LipschitzWith 2 (fun x => cutoff g A n x ^ 2) := by
  apply LipschitzWith.of_le_add_mul
  intro x y
  have hx := cutoff_bounds g A n x
  have hy := cutoff_bounds g A n y
  have hd := (cutoff_lipschitz g A hA n).le_add_mul x y
  simp only [NNReal.coe_one, one_mul] at hd
  have hm := mul_le_mul_of_nonneg_right (show cutoff g A n x-cutoff g A n y ≤ dist x y by linarith)
    (add_nonneg hx.1 hy.1)
  have hm2 := mul_le_mul_of_nonneg_left (show cutoff g A n x+cutoff g A n y ≤ 2 by linarith)
    (dist_nonneg (x := x) (y := y))
  change _ ≤ _ + (2:ℝ)*dist x y
  nlinarith

theorem normalization_estimates (g : Geometry) (A : Finset Site) (hA : A.Nonempty)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (F : Finset ℕ) :
    let a := fun x : R3 => (1/2:ℝ)*Real.log (1+∑ n ∈ F, w n*cutoff g A n x^2)
    let e := ∑ n ∈ F, w n
    (∀ x, 0 ≤ a x ∧ 2*a x ≤ e) ∧ LipschitzWith ⟨e, Finset.sum_nonneg (fun n _ => hw n)⟩ a := by
  dsimp only
  let S := fun x : R3 => ∑ n ∈ F, w n*cutoff g A n x^2
  have hS (x : R3) : 0 ≤ S x := Finset.sum_nonneg (fun n _ => mul_nonneg (hw n) (sq_nonneg _))
  have hSle (x : R3) : S x ≤ ∑ n ∈ F, w n := by
    apply Finset.sum_le_sum
    intro n _
    have hp := cutoff_bounds g A n x
    have hp2 : cutoff g A n x^2 ≤ 1 := by nlinarith
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp2 (hw n)
  have hSl : LipschitzWith ⟨2*(∑ n ∈ F, w n),
      mul_nonneg (by norm_num) (Finset.sum_nonneg (fun n _ => hw n))⟩ S := by
    apply LipschitzWith.of_le_add_mul
    intro x y
    change S x ≤ S y + (2*(∑ n ∈ F, w n))*dist x y
    calc
      S x ≤ ∑ n ∈ F, (w n*cutoff g A n y^2 + (2*w n)*dist x y) := by
        apply Finset.sum_le_sum
        intro n _
        have h := mul_le_mul_of_nonneg_left ((cutoff_sq_lipschitz g A hA n).le_add_mul x y) (hw n)
        simp only [NNReal.coe_ofNat] at h
        nlinarith
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]; ring
  constructor
  · intro x
    change 0 ≤ (1/2:ℝ)*Real.log (1+S x) ∧ 2*((1/2:ℝ)*Real.log (1+S x)) ≤ ∑ n ∈ F, w n
    have hlog := Real.log_nonneg (show 1 ≤ 1+S x by linarith [hS x])
    have hlogle := Real.log_le_sub_one_of_pos (show 0 < 1+S x by linarith [hS x])
    constructor <;> linarith [hSle x]
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist ((1/2:ℝ)*Real.log (1+S x)) ((1/2:ℝ)*Real.log (1+S y)) ≤ (∑ n ∈ F, w n)*dist x y
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    have hlog := log_abs_sub_le (show 1 ≤ 1+S x by linarith [hS x])
      (show 1 ≤ 1+S y by linarith [hS y])
    have hlip := hSl.dist_le_mul x y
    change |S x-S y| ≤ (2*(∑ n ∈ F, w n))*dist x y at hlip
    simp only [add_sub_add_left_eq_sub] at hlog
    linarith

end SFLean.Full.W.AMM49
