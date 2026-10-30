module

public import SFLean.Full.Routes.ProbabilityNodes
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

open scoped BigOperators

namespace SFLean.Full.W.RTW059

lemma exp_mul_le_chord (θ t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (θ * t) ≤ 1 + (Real.exp θ - 1) * t := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ θ)
    (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  rw [mul_comm t θ] at h
  linarith only [h]

lemma prod_one_add_expansion {ι : Type*} (s : Finset ι) (a : ℝ) (x : ι → ℝ) :
    (∏ u ∈ s, (1 + a * x u)) =
      1 + ∑ r ∈ Finset.Icc 1 s.card,
        a ^ r * ∑ S ∈ s.powersetCard r, ∏ u ∈ S, x u := by
  classical
  rw [Finset.prod_one_add, Finset.sum_powerset]
  have hindices : Finset.range (s.card + 1) = insert 0 (Finset.Icc 1 s.card) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hindices, Finset.sum_insert (by simp)]
  simp only [Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hS).2]

theorem ExpChordProductStatement_holds : SFLean.Full.Routes.ExpChordProductStatement := by
  intro n x θ _ hx
  calc
    Real.exp (θ * ∑ u ∈ Finset.range (n + 1), x u) =
        ∏ u ∈ Finset.range (n + 1), Real.exp (θ * x u) := by
      rw [Finset.mul_sum, Real.exp_sum]
    _ ≤ ∏ u ∈ Finset.range (n + 1), (1 + (Real.exp θ - 1) * x u) := by
      refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) ?_
      intro u hu
      have hbound := hx u (Nat.le_of_lt_succ (Finset.mem_range.mp hu))
      exact exp_mul_le_chord θ (x u) hbound.1 hbound.2
    _ = _ := by
      simpa only [Finset.card_range] using
        prod_one_add_expansion (Finset.range (n + 1)) (Real.exp θ - 1) x

end SFLean.Full.W.RTW059
