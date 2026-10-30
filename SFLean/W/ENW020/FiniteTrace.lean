module

public import SFLean.Full.Entropy.Relative
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

namespace SFLean.Full.W.ENW020
noncomputable section
open scoped BigOperators ComplexConjugate
open SFLean.Full.Entropy InnerProductSpace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {I J : Type*}

theorem hasSum_diagonal_rankOne (a : HilbertBasis I ℂ E) (x y : E) :
    HasSum (diagonal a (rankOne ℂ x y)) (inner ℂ y x).re := by
  convert (a.hasSum_inner_mul_inner y x).mapL Complex.reCLM using 1
  · ext i
    simp [diagonal, rankOne_apply, inner_smul_right]
  · rfl

theorem hasSum_diagonal_sum (a : HilbertBasis I ℂ E) (s : Finset J)
    (T : J → E →L[ℂ] E) (v : J → ℝ)
    (h : ∀ j ∈ s, HasSum (diagonal a (T j)) (v j)) :
    HasSum (diagonal a (∑ j ∈ s, T j)) (∑ j ∈ s, v j) := by
  convert hasSum_sum h using 1
  ext i
  simp [diagonal, sum_apply, inner_sum]

theorem trace_sum_rankOne (a : HilbertBasis I ℂ E) (s : Finset J) (x y : J → E) :
    trace a (∑ j ∈ s, rankOne ℂ (x j) (y j)) = ∑ j ∈ s, (inner ℂ (y j) (x j)).re := by
  exact (hasSum_diagonal_sum a s _ _ (fun j _ => hasSum_diagonal_rankOne a _ _)).tsum_eq

theorem finiteDimensional_sum_rankOne (s : Finset J) (x y : J → E) :
    FiniteDimensional ℂ (LinearMap.range (∑ j ∈ s, rankOne ℂ (x j) (y j)).toLinearMap) := by
  classical
  let V := Submodule.span ℂ (x '' (s : Set J))
  have : FiniteDimensional ℂ V :=
    FiniteDimensional.span_of_finite ℂ (s.finite_toSet.image x)
  apply Submodule.finiteDimensional_of_le (S₂ := V)
  rintro z ⟨w, rfl⟩
  change (∑ j ∈ s, rankOne ℂ (x j) (y j)) w ∈ V
  simp only [sum_apply, rankOne_apply]
  apply Submodule.sum_mem
  intro j hj
  exact Submodule.smul_mem V _ (Submodule.subset_span ⟨j, hj, rfl⟩)

theorem mul_rankOne (A : E →L[ℂ] E) (x y : E) :
    A * rankOne ℂ x y = rankOne ℂ (A x) y := comp_rankOne x y A

variable [CompleteSpace E]

theorem rankOne_mul (A : E →L[ℂ] E) (x y : E) :
    rankOne ℂ x y * A = rankOne ℂ x (A.adjoint y) := rankOne_comp x y A

omit [CompleteSpace E] in
theorem hasSum_diagonal_rankOne_mul (a : HilbertBasis I ℂ E)
    (A : E →L[ℂ] E) (x y z w : E) :
    HasSum (diagonal a (rankOne ℂ x y * A * rankOne ℂ z w))
      (inner ℂ w ((inner ℂ y (A z)) • x)).re := by
  rw [mul_assoc, mul_rankOne, mul_rankOne, rankOne_apply]
  exact hasSum_diagonal_rankOne a _ _

theorem hasSum_diagonal_mul_sum_adjoint (a : HilbertBasis I ℂ E)
    (A : E →L[ℂ] E) (s : Finset J) (x y : J → E) :
    HasSum (diagonal a (A * (∑ j ∈ s, rankOne ℂ (x j) (y j)).adjoint))
      (∑ j ∈ s, (inner ℂ (x j) (A (y j))).re) := by
  simp only [map_sum, adjoint_rankOne, Finset.mul_sum, mul_rankOne]
  exact hasSum_diagonal_sum a s _ _ (fun j _ => hasSum_diagonal_rankOne a _ _)

omit [CompleteSpace E] in
theorem hasSum_diagonal_sum_mul_sum (a : HilbertBasis I ℂ E)
    (A : E →L[ℂ] E) (s : Finset J) (x y z w : J → E) :
    HasSum (diagonal a ((∑ j ∈ s, rankOne ℂ (x j) (y j)) * A *
      (∑ j ∈ s, rankOne ℂ (z j) (w j))))
      (∑ i ∈ s, ∑ j ∈ s, (inner ℂ (w j) ((inner ℂ (y i) (A (z j))) • x i)).re) := by
  rw [Finset.sum_mul, Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply hasSum_diagonal_sum
  intro i hi
  exact hasSum_diagonal_sum a s _ _ (fun j _ => hasSum_diagonal_rankOne_mul a A _ _ _ _)

end
end SFLean.Full.W.ENW020
