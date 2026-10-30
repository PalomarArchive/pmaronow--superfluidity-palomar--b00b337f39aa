module

public import SFLean.Full.Area.PartitionNodes
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Module

@[expose] public section

noncomputable section
open scoped BigOperators

namespace SFLean.Full.W.ARW024

open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem cross3_add_left (u v w : R3) :
    cross3 (u + v) w = cross3 u w + cross3 v w := by
  ext i
  fin_cases i <;> simp [cross3, crossProduct, PiLp.add_apply]

theorem cross3_smul_left (c : ℝ) (v w : R3) :
    cross3 (c • v) w = c • cross3 v w := by
  ext i
  fin_cases i <;> simp [cross3, crossProduct, PiLp.smul_apply]

theorem cross3_sum_left {ι : Type*} (s : Finset ι) (v : ι → R3) (h : R3) :
    cross3 (∑ k ∈ s, v k) h = ∑ k ∈ s, cross3 (v k) h := by
  classical
  induction s using Finset.induction_on with
  | empty => ext i; fin_cases i <;> simp [cross3, crossProduct]
  | @insert k s hk ih => simp only [Finset.sum_insert hk, cross3_add_left, ih]

theorem affine_cross_step (B h u v : R3) (s r c : ℝ) :
    cross3 (B + s • h + c • u) ((r-s) • h + c • (v-u)) =
      c^2 • cross3 u (v-u) + (r-s) • cross3 B h +
      c • cross3 ((r-s) • (u+v)) h +
      c • (cross3 (B+r • h) v - cross3 (B+s • h) u) := by
  ext i
  fin_cases i <;>
    simp [cross3, crossProduct, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply] <;>
    ring

theorem affine_cross_sum (n : ℕ) (s : ℕ → ℝ) (w : ℕ → R3) (B h : R3) (c : ℝ) :
    (∑ k ∈ Finset.range n,
      cross3 (B+s k • h+c • w k) ((s (k+1)-s k) • h+c • (w (k+1)-w k))) =
      c^2 • (∑ k ∈ Finset.range n, cross3 (w k) (w (k+1)-w k)) +
      (s n-s 0) • cross3 B h +
      c • cross3 (∑ k ∈ Finset.range n, (s (k+1)-s k) • (w k+w (k+1))) h +
      c • (cross3 (B+s n • h) (w n)-cross3 (B+s 0 • h) (w 0)) := by
  induction n with
  | zero =>
      simp [cross3, crossProduct]
  | succ n ih =>
      simp only [Finset.sum_range_succ]
      rw [ih, affine_cross_step]
      simp only [cross3_add_left, smul_add, smul_sub, sub_smul]
      module

theorem pinned_affine_area (n : ℕ) (s : ℕ → ℝ) (w : ℕ → R3)
    (B d : R3) (c : ℝ) (hs0 : s 0 = 0) (hsn : s n = 1) (hw0 : w 0 = 0) :
    (1/2 : ℝ) • (∑ k ∈ Finset.range n,
      cross3 (B+s k • (d-c • w n)+c • w k)
        ((s (k+1)-s k) • (d-c • w n)+c • (w (k+1)-w k))) -
      c^2 • ((1/2 : ℝ) • ∑ k ∈ Finset.range n, cross3 (w k) (w (k+1)-w k)) =
      (1/2 : ℝ) • cross3 B d +
      c • cross3 ((1/2 : ℝ) • ∑ k ∈ Finset.range n,
        (s (k+1)-s k) • (w k+w (k+1))) (d-c • w n) +
      (c/2) • cross3 d (w n) := by
  rw [affine_cross_sum]
  simp only [hs0, hsn, hw0, sub_zero, zero_smul, one_smul, add_zero]
  ext i
  fin_cases i <;>
    simp [cross3, crossProduct, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply] <;>
    ring

end SFLean.Full.W.ARW024
