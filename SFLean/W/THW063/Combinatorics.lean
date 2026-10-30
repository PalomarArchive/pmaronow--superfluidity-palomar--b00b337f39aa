module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.Order
public import Mathlib.Basic.Real.Basic

@[expose] public section

noncomputable section
open Classical
open scoped BigOperators

namespace SFLean.Full.W.THW063

def subsetFactor {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → ℝ) (A : Finset ι) : ℝ :=
  ∏ i, if i ∈ A then a i else b i

lemma subset_partition_moments {ι : Type*} [DecidableEq ι] (a b : ι → ℝ)
    (hab : ∀ i, a i + b i = 1) (s : Finset ι) :
    (∑ A ∈ s.powerset, ∏ i ∈ s, if i ∈ A then a i else b i) = 1 ∧
    (∑ A ∈ s.powerset, (A.card : ℝ) * ∏ i ∈ s, if i ∈ A then a i else b i) =
      ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hn (A : Finset ι) (hA : A ∈ s.powerset) : x ∉ A :=
      fun h => hx (Finset.mem_powerset.mp hA h)
    have hp (A : Finset ι) :
        (∏ i ∈ s, if i ∈ insert x A then a i else b i) =
          ∏ i ∈ s, if i ∈ A then a i else b i := by
      apply Finset.prod_congr rfl
      intro i hi
      have hix : i ≠ x := by rintro rfl; exact hx hi
      simp [hix]
    constructor
    · rw [Finset.sum_powerset_insert hx]
      simp_rw [Finset.prod_insert hx]
      simp only [Finset.mem_insert_self, ite_true]
      simp_rw [hp]
      rw [Finset.sum_congr rfl (fun A hA => by rw [ite_eq_right (hn A hA)])]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ih.1]
      nlinarith [hab x]
    · rw [Finset.sum_powerset_insert hx]
      simp_rw [Finset.prod_insert hx]
      simp only [Finset.mem_insert_self, ite_true]
      simp_rw [hp]
      have hfirst : (∑ A ∈ s.powerset, (A.card : ℝ) *
          ((if x ∈ A then a x else b x) * ∏ i ∈ s, if i ∈ A then a i else b i)) =
          b x * ∑ A ∈ s.powerset, (A.card : ℝ) * ∏ i ∈ s, if i ∈ A then a i else b i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro A hA
        rw [ite_eq_right (hn A hA)]
        ring
      have hsecond : (∑ A ∈ s.powerset, ((insert x A).card : ℝ) *
          (a x * ∏ i ∈ s, if i ∈ A then a i else b i)) =
          a x * (∑ A ∈ s.powerset, (A.card : ℝ) * ∏ i ∈ s, if i ∈ A then a i else b i) +
          a x * ∑ A ∈ s.powerset, ∏ i ∈ s, if i ∈ A then a i else b i := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro A hA
        rw [Finset.card_insert_of_notMem (hn A hA)]
        push_cast
        ring
      rw [hfirst, hsecond, ih.1, ih.2, Finset.sum_insert hx]
      rw [show b x = 1-a x by linarith [hab x]]
      ring

end SFLean.Full.W.THW063
