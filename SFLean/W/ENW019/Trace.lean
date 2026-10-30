module

public import SFLean.Full.Entropy.Definitions
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Convert

@[expose] public section

namespace SFLean.Full.W.ENW019

noncomputable section
open scoped BigOperators ComplexConjugate
open SFLean.Full.Entropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {I J : Type*}

def FiniteExpansion (X : E →L[ℂ] E) : Prop :=
  ∃ (n : ℕ) (u v : Fin n → E), ∀ x, X x = ∑ k, inner ℂ (v k) x • u k

theorem finiteExpansion_of_finiteDimensional (X : E →L[ℂ] E)
    (hX : FiniteDimensional ℂ (LinearMap.range X.toLinearMap)) : FiniteExpansion X := by
  let R := LinearMap.range X.toLinearMap
  let : FiniteDimensional ℂ R := hX
  let b := stdOrthonormalBasis ℂ R
  refine ⟨Module.finrank ℂ R, (fun k => (b k : E)),
    (fun k => X.adjoint (b k : E)), ?_⟩
  intro x
  have h := congrArg (fun y : R => (y : E)) (b.sum_repr' ⟨X x, ⟨x, rfl⟩⟩)
  simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner,
    ContinuousLinearMap.adjoint_inner_left] using h.symm

omit [CompleteSpace E] in
theorem FiniteExpansion.mul_left {X : E →L[ℂ] E} (hX : FiniteExpansion X)
    (Y : E →L[ℂ] E) : FiniteExpansion (Y * X) := by
  obtain ⟨n, u, v, h⟩ := hX
  refine ⟨n, (fun k => Y (u k)), v, ?_⟩
  intro x
  simp only [mul_apply_eq_comp, h, map_sum, map_smul]

theorem FiniteExpansion.mul_right {X : E →L[ℂ] E} (hX : FiniteExpansion X)
    (Y : E →L[ℂ] E) : FiniteExpansion (X * Y) := by
  obtain ⟨n, u, v, h⟩ := hX
  refine ⟨n, u, (fun k => Y.adjoint (v k)), ?_⟩
  intro x
  simp only [mul_apply_eq_comp, h, ContinuousLinearMap.adjoint_inner_left]

theorem FiniteExpansion.adjoint {X : E →L[ℂ] E} (hX : FiniteExpansion X) :
    FiniteExpansion X.adjoint := by
  obtain ⟨n, u, v, h⟩ := hX
  refine ⟨n, v, u, ?_⟩
  intro x
  apply ext_inner_right ℂ
  intro y
  simp only [ContinuousLinearMap.adjoint_inner_left, h, inner_sum, sum_inner,
    inner_smul_right, inner_smul_left, inner_conj_symm]
  congr 1
  ext k
  rw [mul_comm]

omit [CompleteSpace E] in
theorem expansion_hasSum (b : HilbertBasis I ℂ E) (X : E →L[ℂ] E)
    {n : ℕ} {u v : Fin n → E}
    (h : ∀ x, X x = ∑ k, inner ℂ (v k) x • u k) :
    HasSum (diagonal b X) (∑ k, (inner ℂ (v k) (u k)).re) := by
  have hh := hasSum_sum (s := Finset.univ)
    (fun k _ => b.hasSum_inner_mul_inner (v k) (u k))
  have hr := hh.mapL Complex.reCLM
  convert hr using 1
  · ext i
    simp [diagonal, h, inner_sum, inner_smul_right, Complex.reCLM_apply]
  · simp only [Complex.reCLM_apply, map_sum]

omit [CompleteSpace E] in
theorem FiniteExpansion.summable_diagonal {X : E →L[ℂ] E} (hX : FiniteExpansion X)
    (b : HilbertBasis I ℂ E) : Summable (diagonal b X) := by
  obtain ⟨n, u, v, h⟩ := hX
  exact (expansion_hasSum b X h).summable

omit [CompleteSpace E] in
theorem FiniteExpansion.trace_basis {X : E →L[ℂ] E} (hX : FiniteExpansion X)
    (b : HilbertBasis I ℂ E) (c : HilbertBasis J ℂ E) : trace b X = trace c X := by
  obtain ⟨n, u, v, h⟩ := hX
  exact (expansion_hasSum b X h).tsum_eq.trans (expansion_hasSum c X h).tsum_eq.symm

theorem FiniteExpansion.trace_mul_comm {X : E →L[ℂ] E} (hX : FiniteExpansion X)
    (b : HilbertBasis I ℂ E) (Y : E →L[ℂ] E) :
    trace b (X * Y) = trace b (Y * X) := by
  obtain ⟨n, u, v, h⟩ := hX
  have hr : ∀ x, (X * Y) x = ∑ k, inner ℂ (Y.adjoint (v k)) x • u k := by
    intro x
    simp only [mul_apply_eq_comp, h, ContinuousLinearMap.adjoint_inner_left]
  have hl : ∀ x, (Y * X) x = ∑ k, inner ℂ (v k) x • Y (u k) := by
    intro x
    simp only [mul_apply_eq_comp, h, map_sum, map_smul]
  rw [trace, (expansion_hasSum b (X * Y) hr).tsum_eq,
    trace, (expansion_hasSum b (Y * X) hl).tsum_eq]
  simp only [ContinuousLinearMap.adjoint_inner_left]

theorem trace_adjoint (b : HilbertBasis I ℂ E) (X : E →L[ℂ] E) :
    trace b X.adjoint = trace b X := by
  unfold trace diagonal
  congr 1
  ext i
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact inner_re_symm (𝕜 := ℂ) _ _

omit [CompleteSpace E] in
theorem trace_sub (b : HilbertBasis I ℂ E) {X Y : E →L[ℂ] E}
    (hX : Summable (diagonal b X)) (hY : Summable (diagonal b Y)) :
    trace b (X - Y) = trace b X - trace b Y := by
  simp only [trace, diagonal, sub_apply, inner_sub_right]
  exact hX.tsum_sub hY

end
end SFLean.Full.W.ENW019
