module

public import SFLean.W.AMM35.Counting
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

noncomputable section
open Classical
open scoped BigOperators ENNReal NNReal

namespace SFLean.Full.W.AMM35

theorem weighted_cycle_index_coe (J : ℕ) (w : ℕ → ℝ≥0) :
    (J.factorial : ℝ≥0∞)⁻¹ *
        (∑ π : Equiv.Perm (Fin J),
          ∏ m : Fin J, (w (m.val + 1) : ℝ≥0∞) ^
            (permPartition π).parts.count (m.val + 1)) =
      ∑ o : Fin J → Fin (J + 1),
        if (∑ m, (m.val + 1) * (o m).val) = J then
          ∏ m : Fin J, ((w (m.val + 1) : ℝ≥0∞) / (m.val + 1 : ℕ)) ^ (o m).val /
            ((o m).val.factorial : ℝ≥0∞) else 0 := by
  have h := weighted_cycle_index J w
  simp only [partition_prod_counts] at h
  have hc := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) h
  simpa [apply_ite, ENNReal.coe_inv, ENNReal.coe_div, Nat.factorial_ne_zero,
    Finset.prod_ne_zero_iff, ENNReal.prod_div_distrib_of_ne_top] using hc

theorem exponential_parts (z : ℝ) (l : Multiset ℕ) :
    (l.map (fun i : ℕ => ENNReal.ofReal (Real.exp (z * i)))).prod =
      ENNReal.ofReal (Real.exp (z * l.sum)) := by
  induction l using Multiset.induction_on with
  | empty => simp
  | @cons i l ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    rw [ih, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    push_cast
    ring

theorem perm_trace_product (J : ℕ) (T : ℕ → ℝ≥0∞) (π : Equiv.Perm (Fin J)) :
    ((permPartition π).parts.map T).prod =
      T 1 ^ (J - π.support.card) * ∏ c ∈ π.cycleFactorsFinset, T c.support.card := by
  simp only [permPartition, Multiset.map_add, Multiset.prod_add,
    Multiset.map_replicate, Multiset.prod_replicate]
  rw [mul_comm]
  congr 1
  simp only [Equiv.Perm.cycleType, Multiset.map_map, Function.comp_def]
  rfl

theorem damped_perm_product (J : ℕ) (T : ℕ → ℝ≥0∞) (z : ℝ)
    (π : Equiv.Perm (Fin J)) :
    ((permPartition π).parts.map (fun i : ℕ => ENNReal.ofReal (Real.exp (z * i)) * T i)).prod =
      ENNReal.ofReal (Real.exp (z * J)) *
        (T 1 ^ (J - π.support.card) * ∏ c ∈ π.cycleFactorsFinset, T c.support.card) := by
  rw [Multiset.prod_map_mul, exponential_parts, (permPartition π).parts_sum,
    perm_trace_product]

theorem damped_cycle_index (J : ℕ) (T : ℕ → ℝ≥0∞)
    (hT : ∀ i : ℕ, 0 < i → T i ≠ ⊤) (z : ℝ) :
    ENNReal.ofReal (Real.exp (z * J)) * (J.factorial : ℝ≥0∞)⁻¹ *
        (∑ π : Equiv.Perm (Fin J),
          T 1 ^ (J - π.support.card) * ∏ c ∈ π.cycleFactorsFinset, T c.support.card) =
      ∑ o : Fin J → Fin (J + 1),
        if (∑ m, (m.val + 1) * (o m).val) = J then
          ∏ m : Fin J,
            ENNReal.ofReal (Real.exp (z * (m.val + 1)) / (m.val + 1) *
              (T (m.val + 1)).toReal) ^ (o m).val /
                ((o m).val.factorial : ℝ≥0∞) else 0 := by
  let w : ℕ → ℝ≥0 := fun i => (ENNReal.ofReal (Real.exp (z * i)) * T i).toNNReal
  have hw : ∀ i : ℕ, 0 < i → (w i : ℝ≥0∞) =
      ENNReal.ofReal (Real.exp (z * i)) * T i := by
    intro i hi
    exact ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hT i hi))
  have hcoeff : ∀ m : Fin J,
      (w (m.val + 1) : ℝ≥0∞) / (m.val + 1 : ℕ) =
        ENNReal.ofReal (Real.exp (z * (m.val + 1)) / (m.val + 1) *
          (T (m.val + 1)).toReal) := by
    intro m
    rw [hw (m.val + 1) (Nat.succ_pos _), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_toReal (hT (m.val + 1) (Nat.succ_pos _))]
    simp only [Nat.cast_add, Nat.cast_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤ m.val) zero_le_one,
      ENNReal.ofReal_one, div_eq_mul_inv]
    ac_rfl
  have hp : ∀ π : Equiv.Perm (Fin J),
      (∏ m : Fin J, (w (m.val + 1) : ℝ≥0∞) ^
        (permPartition π).parts.count (m.val + 1)) =
      ENNReal.ofReal (Real.exp (z * J)) *
        (T 1 ^ (J - π.support.card) * ∏ c ∈ π.cycleFactorsFinset, T c.support.card) := by
    intro π
    rw [← partition_prod_counts (permPartition π) (fun i => (w i : ℝ≥0∞))]
    have hmap : ((permPartition π).parts.map (fun i => (w i : ℝ≥0∞))) =
        (permPartition π).parts.map (fun i : ℕ => ENNReal.ofReal (Real.exp (z * i)) * T i) := by
      apply Multiset.map_congr rfl
      intro i hi
      exact hw i ((permPartition π).parts_pos hi)
    rw [hmap, damped_perm_product]
  have h := weighted_cycle_index_coe J w
  simp only [hp, hcoeff] at h
  rw [← Finset.mul_sum] at h
  convert h using 1
  ac_rfl

end SFLean.Full.W.AMM35
