module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
set_option autoImplicit false
open Filter
open scoped BigOperators Topology

namespace SFLean.Full.W.CC01.Jensen

theorem exp_support (β q x : ℝ) :
    Real.exp (-β * q) * (1 + β * q - β * x) ≤ Real.exp (-β * x) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-β * x + β * q))
    (Real.exp_nonneg (-β * q))
  calc
    Real.exp (-β * q) * (1 + β * q - β * x) =
        Real.exp (-β * q) * (-β * x + β * q + 1) := by ring
    _ ≤ Real.exp (-β * q) * Real.exp (-β * x + β * q) := h
    _ = Real.exp (-β * x) := by rw [← Real.exp_add]; congr 1; ring

theorem scalar_jensen (p E : ℕ → ℝ) (β q d : ℝ) (hβ : 0 ≤ β)
    (hp : ∀ i, 0 ≤ p i) (hmass : HasSum p 1)
    (hheat : HasSum (fun i => Real.exp (-β * E i) * p i) d)
    (henergy : ∀ n, ∑ i ∈ Finset.range n, E i * p i ≤ q) :
    Real.exp (-β * q) ≤ d := by
  have hbound (n : ℕ) :
      Real.exp (-β * q) * ((1 + β * q) * (∑ i ∈ Finset.range n, p i) - β * q) ≤
        ∑ i ∈ Finset.range n, Real.exp (-β * E i) * p i := by
    calc
      _ ≤ Real.exp (-β * q) *
          ((1 + β * q) * (∑ i ∈ Finset.range n, p i) -
            β * (∑ i ∈ Finset.range n, E i * p i)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        exact sub_le_sub_left (mul_le_mul_of_nonneg_left (henergy n) hβ) _
      _ = ∑ i ∈ Finset.range n,
          (Real.exp (-β * q) * (1 + β * q - β * E i)) * p i := by
        simp only [Finset.mul_sum, Finset.sum_sub_distrib, sub_mul, mul_sub]
        congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (exp_support β q (E i)) (hp i)
  have hleft := ((hmass.tendsto_sum_nat.const_mul (1 + β * q)).sub_const
    (β * q)).const_mul (Real.exp (-β * q))
  have h := le_of_tendsto_of_tendsto hleft hheat.tendsto_sum_nat
    (Filter.Eventually.of_forall hbound)
  simpa only [mul_one, add_sub_cancel_right, mul_one] using h

end SFLean.Full.W.CC01.Jensen
