module

public import SFLean.Full.Thermal.Spatial.Localization
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW063

lemma log_comparison (w q : ℝ) (hw : 0 ≤ w) (hq : 0 < q) :
    -w * Real.log w ≤ q - w - w * Real.log q := by
  rcases hw.eq_or_lt with rfl | hw
  · simp [hq.le]
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hq hw)) hw.le
  rw [Real.log_div hq.ne' hw.ne'] at h
  have he : w * (q / w - 1) = q - w := by field_simp
  rw [he] at h
  nlinarith

lemma geometric_mass_le (J : ℕ) :
    ∑ j : Fin (J+1), (1-Real.exp (-1)) * Real.exp (-(j.val : ℝ)) ≤ 1 := by
  have he (n : ℕ) : Real.exp (-(n : ℝ)) = Real.exp (-1) ^ n := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [he]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range, mul_comm, geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg (Real.exp_pos _).le _)

lemma finite_entropy_bound (J : ℕ) (w : Fin (J+1) → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1) :
    -(∑ j, w j * Real.log (w j)) ≤
      -Real.log (1-Real.exp (-1)) + ∑ j, (j.val : ℝ)*w j := by
  have hc : 0 < 1-Real.exp (-1) := by
    have : Real.exp (-1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
    linarith
  have ht (j : Fin (J+1)) := log_comparison (w j)
    ((1-Real.exp (-1)) * Real.exp (-(j.val : ℝ))) (hw j)
    (mul_pos hc (Real.exp_pos _))
  simp_rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at ht
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => ht j)
  simp only [neg_mul, mul_add, mul_neg, Finset.sum_neg_distrib,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul] at hsum
  have hmass := geometric_mass_le J
  have hm : (∑ j, w j * (j.val : ℝ)) = ∑ j, (j.val : ℝ) * w j := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hm] at hsum
  linarith

theorem color_entropy_bound (p : SFLean.Full.Thermal.Energy.Parameters) {J : ℕ}
    {O : Set SFLean.Full.Thermal.Energy.Point}
    (l : SFLean.Full.Thermal.Spatial.LocalizationData p.geometry J)
    (hl : SFLean.Full.Thermal.Spatial.localizationValid p O l) :
    SFLean.Full.Thermal.Spatial.colorEntropy l ≤ -Real.log (1-Real.exp (-1)) +
      ∑ j, (j.val : ℝ)*l.weight j :=
  finite_entropy_bound J l.weight hl.1 hl.2.1

end SFLean.Full.W.THW063
