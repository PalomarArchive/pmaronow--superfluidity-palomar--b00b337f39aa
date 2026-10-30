module

public import SFLean.W.ENW019.Trace
public import SFLean.Full.Entropy.Relative
public import SFLean.Full.Entropy.Vendor.TraceSpectral

@[expose] public section

namespace SFLean.Full.W.ENW019

noncomputable section
open scoped BigOperators ComplexConjugate
open SFLean.Full.Entropy
open SFLean.Full.Entropy.Vendor.QuantumTrace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {I : Type*}

omit [CompleteSpace E] in
theorem inner_spectral (b : HilbertBasis I ℂ E) (T : E →L[ℂ] E) (p : I → ℝ)
    (hT : T.IsSymmetric) (he : ∀ i, T (b i) = (p i : ℂ) • b i) (i : I) (x : E) :
    inner ℂ (b i) (T x) = (p i : ℂ) * inner ℂ (b i) x := by
  calc
    inner ℂ (b i) (T x) = inner ℂ (T (b i)) x := (hT (b i) x).symm
    _ = _ := by rw [he, inner_smul_left]; simp

theorem adjoint_product (X Y : E →L[ℂ] E) :
    (X * Y).adjoint = Y.adjoint * X.adjoint :=
  ContinuousLinearMap.adjoint_comp X Y

def rowTerm (r : RelativePair E) (X : E →L[ℂ] E) (t : ℝ) (i j : ℕ) : ℝ :=
  2 * (r.firstEigenvalue i - r.secondEigenvalue j) *
      (inner ℂ (r.firstBasis i) (X (r.secondBasis j)) *
        inner ℂ (r.secondBasis j) (r.firstBasis i)).re -
    r.firstEigenvalue i * ‖inner ℂ (r.firstBasis i) (X (r.secondBasis j))‖ ^ 2 -
    t * (r.secondEigenvalue j * ‖inner ℂ (r.firstBasis i) (X (r.secondBasis j))‖ ^ 2)

def testRow (r : RelativePair E) (X : E →L[ℂ] E) (t : ℝ) (i : ℕ) : ℝ :=
  2 * (diagonal r.firstBasis (r.first * X) i - diagonal r.firstBasis (X * r.second) i) -
    diagonal r.firstBasis (r.first * X * X.adjoint) i -
    t * diagonal r.firstBasis (X * r.second * X.adjoint) i

theorem row_hasSum (a : HilbertBasis ℕ ℂ E) (r : RelativePair E) (hr : r.Valid a)
    (X : E →L[ℂ] E) (t : ℝ) (i : ℕ) : HasSum (rowTerm r X t i) (testRow r X t i) := by
  let b := r.firstBasis
  let c := r.secondBasis
  let p := r.firstEigenvalue
  let q := r.secondEigenvalue
  let u := b i
  let v := X.adjoint u
  let z (j : ℕ) := inner ℂ u (X (c j)) * inner ℂ (c j) u
  let w (j : ℕ) := ‖inner ℂ u (X (c j))‖ ^ 2
  have hT := inner_spectral b r.first p hr.1.1.isSymmetric hr.2.2.1.2
  have hS := inner_spectral c r.second q hr.2.1.1.isSymmetric hr.2.2.2.2
  have hnorm (j : ℕ) : ‖inner ℂ (c j) v‖ = ‖inner ℂ u (X (c j))‖ := by
    dsimp only [v]
    rw [ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
  have h1 : HasSum (fun j => p i * (z j).re) (diagonal b (r.first * X) i) := by
    have h := ((c.hasSum_inner_mul_inner v u).mapL Complex.reCLM).mul_left (p i)
    convert h using 1
    · ext j
      simp only [z, v, Complex.reCLM_apply, ContinuousLinearMap.adjoint_inner_left]
    · simp [diagonal, mul_apply_eq_comp, hT, u, v, Complex.reCLM_apply,
        ContinuousLinearMap.adjoint_inner_left]
  have h2 : HasSum (fun j => q j * (z j).re) (diagonal b (X * r.second) i) := by
    have h := (c.hasSum_inner_mul_inner v (r.second u)).mapL Complex.reCLM
    convert h using 1
    · ext j
      simp only [z, v, Complex.reCLM_apply, ContinuousLinearMap.adjoint_inner_left, hS]
      simp [mul_left_comm]
    · simp [diagonal, mul_apply_eq_comp, u, v, Complex.reCLM_apply,
        ContinuousLinearMap.adjoint_inner_left]
  have h3 : HasSum (fun j => p i * w j) (diagonal b (r.first * X * X.adjoint) i) := by
    have h := (basis_hasSum_norm_sq c v).mul_left (p i)
    convert h using 1
    · ext j
      simp only [w, hnorm]
    · simp only [diagonal, mul_apply_eq_comp, hT]
      rw [← ContinuousLinearMap.adjoint_inner_left]
      simp [u, v, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  have h4 : HasSum (fun j => q j * w j) (diagonal b (X * r.second * X.adjoint) i) := by
    have h := hasSum_quadratic_eigenbasis c r.second q hr.2.2.2.2 v
    convert h using 1
    · ext j
      simp only [w, hnorm]
    · simp only [diagonal, mul_apply_eq_comp]
      rw [← ContinuousLinearMap.adjoint_inner_left]
  convert (((h1.sub h2).mul_left 2).sub h3).sub (h4.mul_left t) using 1
  · ext j
    dsimp only [rowTerm, z, w, p, q, b, c, u]
    ring
  · rfl

theorem rows_hasSum (a : HilbertBasis ℕ ℂ E) (r : RelativePair E) (hr : r.Valid a)
    (X : E →L[ℂ] E) (hX : FiniteExpansion X) (t : ℝ) :
    HasSum (testRow r X t) (finiteRankTest a r.first r.second X t) := by
  let b := r.firstBasis
  have hlin : trace a ((r.first - r.second) * X.adjoint) =
      trace b (r.first * X) - trace b (X * r.second) := by
    rw [sub_mul, trace_sub a
      ((hX.adjoint.mul_left r.first).summable_diagonal a)
      ((hX.adjoint.mul_left r.second).summable_diagonal a)]
    have hfirst : trace a (r.first * X.adjoint) = trace b (r.first * X) := by
      rw [← trace_adjoint a (r.first * X.adjoint), adjoint_product,
        ContinuousLinearMap.adjoint_adjoint, hr.1.1.isSelfAdjoint.adjoint_eq]
      rw [(hX.mul_right r.first).trace_basis a b, hX.trace_mul_comm b r.first]
    have hsecond : trace a (r.second * X.adjoint) = trace b (X * r.second) := by
      rw [← trace_adjoint a (r.second * X.adjoint), adjoint_product,
        ContinuousLinearMap.adjoint_adjoint, hr.2.1.1.isSelfAdjoint.adjoint_eq]
      exact (hX.mul_right r.second).trace_basis a b
    rw [hfirst, hsecond]
  have hquad : trace a (X.adjoint * r.first * X) = trace b (r.first * X * X.adjoint) := by
    rw [mul_assoc, hX.adjoint.trace_mul_comm a (r.first * X)]
    exact (hX.adjoint.mul_left (r.first * X)).trace_basis a b
  have hquad' : trace a (X * r.second * X.adjoint) = trace b (X * r.second * X.adjoint) :=
    (hX.adjoint.mul_left (X * r.second)).trace_basis a b
  have h1 := (hX.mul_left r.first).summable_diagonal b
  have h2 := (hX.mul_right r.second).summable_diagonal b
  have h3 := (hX.adjoint.mul_left (r.first * X)).summable_diagonal b
  have h4 := (hX.adjoint.mul_left (X * r.second)).summable_diagonal b
  have h := (((h1.hasSum.sub h2.hasSum).mul_left 2).sub h3.hasSum).sub
    (h4.hasSum.mul_left t)
  unfold finiteRankTest
  rw [hlin, hquad, hquad']
  exact h

end
end SFLean.Full.W.ENW019
