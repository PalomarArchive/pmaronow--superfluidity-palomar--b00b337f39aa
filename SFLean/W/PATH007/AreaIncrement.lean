module

public import SFLean.Full.Defs.Paths.AreaNodes
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
open scoped Topology BigOperators

namespace SFLean.Full.W.PATH007

open SFLean.Full.Defs.Paths

theorem sum_range_pairs {E : Type*} [AddCommMonoid E] (n : ℕ) (f : ℕ → E) :
    (∑ j ∈ Finset.range (2*n), f j) =
      ∑ k ∈ Finset.range n, (f (2*k) + f (2*k+1)) := by
  induction n with
  | zero => simp
  | succ n ih => simp [Nat.mul_succ, Finset.sum_range_succ, ih, add_assoc]

theorem meshTime_even (m k : ℕ) : meshTime (m+1) (2*k) = meshTime m k := by
  apply Subtype.ext
  change min 1 ((2*k : ℕ) / (2 : ℝ)^(m+1)) = min 1 ((k : ℝ)/(2 : ℝ)^m)
  congr 1
  push_cast
  rw [pow_succ]
  field_simp

theorem cross_midpoint_identity (a b c o : R3) :
    cross3 (a-o) (b-a) + cross3 (b-o) (c-b) - cross3 (a-o) (c-a) =
      cross3 (b - (1/2 : ℝ) • (a+c)) (c-a) := by
  ext i
  fin_cases i <;> simp [cross3, cross_apply] <;> ring

theorem singleLeftSum_refinement (m : ℕ) (x₀ : R3) (x : C(Time, R3)) :
    singleLeftSum (m+1) x₀ x = (1/2 : ℝ) • ∑ k ∈ Finset.range (2^m),
      (cross3 (x (meshTime m k) - x₀)
        (x (midpointTime m k) - x (meshTime m k)) +
       cross3 (x (midpointTime m k) - x₀)
        (x (meshTime m (k+1)) - x (midpointTime m k))) := by
  unfold singleLeftSum
  rw [pow_succ, Nat.mul_comm (2^m) 2, sum_range_pairs]
  simp only [show ∀ k : ℕ, 2*k+1+1 = 2*(k+1) by omega,
    meshTime_even, midpointTime]

theorem AreaIncrementIdentityStatement_holds :
    SFLean.Full.Defs.Paths.AreaIncrementIdentityStatement := by
  intro m x₀ x
  rw [singleLeftSum_refinement, singleLeftSum, ← smul_sub, ← Finset.sum_sub_distrib]
  simp_rw [cross_midpoint_identity]
  simp only [midpointResidual]
  rw [← Fin.sum_univ_eq_sum_range]

end SFLean.Full.W.PATH007
