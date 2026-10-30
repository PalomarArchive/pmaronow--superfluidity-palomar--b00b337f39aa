module

public import SFLean.Full.NCRI.GainNodes
public import SFLean.Full.Area.AlgebraProofs
public import SFLean.W.ARW004.Polygon
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace SFLean.Full.W.LNX020
open SFLean.Full.NCRI
open SFLean.Full.Defs.Paths (cross3)

def cross (v w : R3) : ℝ := cross3 v w 2

theorem cross_formula (v w : R3) : cross v w = v 0*w 1-v 1*w 0 := by
  simp [cross, cross3, cross_apply]

theorem cross_norm (v w : R3) : |cross v w| ≤ ‖v‖*‖w‖ := by
  have h : ‖cross3 v w‖^2 = ‖v‖^2*‖w‖^2 -
      (v 0*w 0+v 1*w 1+v 2*w 2)^2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, cross3, cross_apply]
    ring
  have hn : ‖cross3 v w‖ ≤ ‖v‖*‖w‖ := by
    nlinarith [sq_nonneg (v 0*w 0+v 1*w 1+v 2*w 2),
      norm_nonneg (cross3 v w), mul_nonneg (norm_nonneg v) (norm_nonneg w)]
  have hc : |cross v w| ≤ ‖cross3 v w‖ := by
    simpa only [cross, Real.norm_eq_abs] using (PiLp.norm_apply_le (cross3 v w) 2)
  exact hc.trans hn

theorem cell_error {v : Cell} {x : R3} (hx : x ∈ cell v) :
    ‖x-center v‖ ≤ (7/8 : ℝ) := by
  have hc (c : Fin 3) : (x c-(v c : ℝ))^2 ≤ (1/4 : ℝ) := by
    have h := hx c
    have hp := mul_nonneg (by linarith [h.1] : 0 ≤ x c-(v c : ℝ)+1/2)
      (by linarith [h.2] : 0 ≤ 1/2-(x c-(v c : ℝ)))
    nlinarith only [hp]
  have hn : ‖x-center v‖^2 ≤ (3/4 : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_three]
    change (x 0-(v 0 : ℝ))^2+(x 1-(v 1 : ℝ))^2+(x 2-(v 2 : ℝ))^2 ≤ 3/4
    linarith [hc 0, hc 1, hc 2]
  nlinarith [norm_nonneg (x-center v)]

theorem cyclic_sum {G : Type*} [AddCommGroup G] (m : ℕ) (hm : 0 < m)
    (f : ℕ → G) :
    (∑ k ∈ Finset.range m, f ((k+1)%m)) = ∑ k ∈ Finset.range m, f k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [Finset.sum_range_succ]
  simp only [Nat.mod_self]
  have h : (∑ k ∈ Finset.range n, f ((k+1)%(n+1))) =
      ∑ k ∈ Finset.range n, f (k+1) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Nat.mod_eq_of_lt (by have := Finset.mem_range.mp hk; omega)]
  rw [h, Finset.sum_range_succ']

theorem deterministic_gain (m : ℕ) (hm : 0 < m) (V Y Z : ℕ → R3)
    (he : ∀ k < m, ‖Y k-V k‖ ≤ (7/8 : ℝ))
    (hv : ∀ k < m, ‖V ((k+1)%m)-V k‖ ≤ 1)
    (hd : ∀ k < m, ‖Z k-Y k‖ ≤ 40) :
    (1/2 : ℝ)*(∑ k ∈ Finset.range m, cross (V k) (V ((k+1)%m))) - 57*m ≤
      (1/2 : ℝ)*(∑ k ∈ Finset.range m, cross (Y k) (Z ((k+1)%m)-Z k)) := by
  let D := fun k => cross (Y k) (Z k-Y k) + cross (V k) (Y k-V k)
  have hpoint (k : ℕ) (hk : k < m) :
      cross (V k) (V ((k+1)%m)) - 114 ≤
        cross (Y k) (Z ((k+1)%m)-Z k) - (D ((k+1)%m)-D k) := by
    let j := (k+1)%m
    have hj : j < m := Nat.mod_lt _ hm
    have hy : ‖Y k-Y j‖ ≤ (11/4 : ℝ) := by
      have h := norm_add₃_le (a := Y k-V k) (b := V k-V j) (c := V j-Y j)
      have heq : Y k-V k+(V k-V j)+(V j-Y j) = Y k-Y j := by abel
      rw [heq, norm_sub_rev (V k), norm_sub_rev (V j)] at h
      linarith [he k hk, he j hj, hv k hk,
        norm_sub_rev (V k) (V j), norm_sub_rev (V j) (Y j)]
    have h₁ : |cross (Y k-Y j) (Z j-Y j)| ≤ 110 := by
      have hp := mul_le_mul hy (hd j hj) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 11/4)
      exact (cross_norm _ _).trans (by nlinarith only [hp])
    have h₂ : |cross (Y k-V k) (V j-V k)| ≤ 1 := by
      have hp := mul_le_mul (he k hk) (hv k hk) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 7/8)
      exact (cross_norm _ _).trans (by nlinarith only [hp])
    have h₃ : |cross (Y j-V j) (V j-V k)| ≤ 1 := by
      have hp := mul_le_mul (he j hj) (hv k hk) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 7/8)
      exact (cross_norm _ _).trans (by nlinarith only [hp])
    have h₄ : |cross (Y k-V k) (Y j-V j)| ≤ 1 := by
      have hp := mul_le_mul (he k hk) (he j hj) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 7/8)
      exact (cross_norm _ _).trans (by nlinarith only [hp])
    have hid : cross (Y k) (Z j-Z k) - (D j-D k) - cross (V k) (V j) =
        cross (Y k-Y j) (Z j-Y j) + cross (Y k-V k) (V j-V k) +
        cross (Y j-V j) (V j-V k) + cross (Y k-V k) (Y j-V j) := by
      simp [D, cross_formula, PiLp.sub_apply]
      ring
    change cross (V k) (V j)-114 ≤ cross (Y k) (Z j-Z k)-(D j-D k)
    linarith [(abs_le.mp h₁).1, (abs_le.mp h₂).1,
      (abs_le.mp h₃).1, (abs_le.mp h₄).1]
  have hs := Finset.sum_le_sum (s := Finset.range m) (fun k hk =>
    hpoint k (Finset.mem_range.mp hk))
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, cyclic_sum m hm D, sub_self, sub_zero] at hs
  nlinarith

end SFLean.Full.W.LNX020
