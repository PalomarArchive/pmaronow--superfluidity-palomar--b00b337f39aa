module

public import SFLean.W.ENW016.MatrixSpectrum
public import SFLean.W.ENW016.FiniteRank

@[expose] public section

namespace SFLean.Full.W.ENW016

noncomputable section

open SFLean.Full.Entropy
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {d : Type*} [Fintype d] [DecidableEq d]

def synthesisMap (v : d → E) : EuclideanSpace ℂ d →ₗ[ℂ] E where
  toFun x := ∑ i, x i • v i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, mul_smul]

def synthesisIsometry (v : d → E) (hv : Orthonormal ℂ v) : EuclideanSpace ℂ d →ₗᵢ[ℂ] E :=
  (synthesisMap v).isometryOfInner (by
    intro x y
    simp [synthesisMap, sum_inner, inner_smul_left, hv.inner_right_fintype,
      PiLp.inner_apply, RCLike.inner_apply, mul_comm])

omit [DecidableEq d] in
theorem synthesisIsometry_apply (v : d → E) (hv : Orthonormal ℂ v) (x : EuclideanSpace ℂ d) :
    synthesisIsometry v hv x = ∑ i, x i • v i := rfl

def matrixOperator (v : d → E) (M : Matrix d d ℂ) : E →L[ℂ] E :=
  ∑ i, ∑ j, M i j • InnerProductSpace.rankOne ℂ (v i) (v j)

theorem matrixOperator_entry (v : d → E) (hv : Orthonormal ℂ v) (M : Matrix d d ℂ) (i j : d) :
    inner ℂ (v i) (matrixOperator v M (v j)) = M i j := by
  simp [matrixOperator, InnerProductSpace.rankOne_apply, inner_sum, inner_smul_right,
    orthonormal_iff_ite.mp hv]

theorem matrixOperator_spectrum (v : d → E) (hv : Orthonormal ℂ v)
    {M : Matrix d d ℂ} (hM : M.IsHermitian) :
    matrixOperator v M = finiteSpectrumOperator
      (fun i => synthesisIsometry v hv (hM.eigenvectorBasis i)) hM.eigenvalues := by
  let U := hM.eigenvectorUnitary
  have hentry (i j : d) : M i j =
      ∑ k, (U : Matrix d d ℂ) i k * (hM.eigenvalues k : ℂ) * star ((U : Matrix d d ℂ) j k) := by
    conv_lhs => rw [hM.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.star_apply]
    rfl
  ext x
  simp only [matrixOperator, finiteSpectrumOperator, sum_apply,
    smul_apply, InnerProductSpace.rankOne_apply, synthesisIsometry_apply]
  simp_rw [hentry, Finset.sum_smul, sum_inner, inner_smul_left, Finset.sum_smul,
    Finset.smul_sum, smul_smul]
  dsimp only [U]
  simp_rw [Matrix.IsHermitian.eigenvectorUnitary_apply]
  conv_lhs =>
    rw [Finset.sum_comm]
    arg 2
    ext j
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  simp only [RCLike.star_def]
  ring

theorem embedded_eigenvectors_span (v : d → E) (hv : Orthonormal ℂ v)
    {M : Matrix d d ℂ} (hM : M.IsHermitian) :
    Submodule.span ℂ (Set.range (fun i => synthesisIsometry v hv (hM.eigenvectorBasis i))) =
      LinearMap.range (synthesisIsometry v hv).toLinearMap := by
  rw [Set.range_comp']
  change Submodule.span ℂ ((synthesisIsometry v hv).toLinearMap ''
    Set.range hM.eigenvectorBasis) = _
  have hsp : Submodule.span ℂ (Set.range hM.eigenvectorBasis) = ⊤ := by
    simpa only [OrthonormalBasis.coe_toBasis] using hM.eigenvectorBasis.toBasis.span_eq
  rw [← Submodule.map_span, hsp, Submodule.map_top]

theorem embedded_eigenvectors_orthonormal (v : d → E) (hv : Orthonormal ℂ v)
    {M : Matrix d d ℂ} (hM : M.IsHermitian) :
    Orthonormal ℂ (fun i => synthesisIsometry v hv (hM.eigenvectorBasis i)) :=
  hM.eigenvectorBasis.orthonormal.comp_linearIsometry (synthesisIsometry v hv)

theorem embedded_eigenvectors_overlap (v : d → E) (hv : Orthonormal ℂ v)
    {M N : Matrix d d ℂ} (hM : M.IsHermitian) (hN : N.IsHermitian) (i j : d) :
    ‖inner ℂ (synthesisIsometry v hv (hN.eigenvectorBasis j))
      (synthesisIsometry v hv (hM.eigenvectorBasis i))‖ ^ 2 =
      matrixOverlap hM.eigenvectorUnitary hN.eigenvectorUnitary i j := by
  rw [(synthesisIsometry v hv).inner_map_map, norm_inner_symm]
  congr 1
  congr 1
  simp [Matrix.mul_apply, Matrix.star_apply, Matrix.IsHermitian.eigenvectorUnitary_apply,
    PiLp.inner_apply, RCLike.inner_apply, mul_comm]

variable [CompleteSpace E]

/-- Embedding density matrices into a common finite orthonormal frame preserves the value. -/
theorem relativeEntropy_matrixOperator {I J : Type*}
    (b : HilbertBasis I ℂ E) (p : I → ℝ) (c : HilbertBasis J ℂ E) (q : J → ℝ)
    (v : d → E) (hv : Orthonormal ℂ v) {M N : Matrix d d ℂ}
    (hM : M.PosSemidef) (hN : N.PosSemidef) (htrM : M.trace.re = 1) (htrN : N.trace.re = 1)
    (hT : (matrixOperator v M).IsSymmetric) (hS : (matrixOperator v N).IsSymmetric)
    (hp : Spectral b (matrixOperator v M) p) (hq : Spectral c (matrixOperator v N) q) :
    relativeEntropy b p c q = matrixRelative M N := by
  rw [matrixRelative_spectral hM hN htrM htrN]
  have hspan : Submodule.span ℂ
      (Set.range (fun i => synthesisIsometry v hv (hM.isHermitian.eigenvectorBasis i))) =
      Submodule.span ℂ
      (Set.range (fun i => synthesisIsometry v hv (hN.isHermitian.eigenvectorBasis i))) := by
    rw [embedded_eigenvectors_span, embedded_eigenvectors_span]
  rw [matrixOperator_spectrum v hv hM.isHermitian] at hT hp
  rw [matrixOperator_spectrum v hv hN.isHermitian] at hS hq
  rw [relativeEntropy_finite_families b p c q _ _
    (embedded_eigenvectors_orthonormal v hv hM.isHermitian)
    (embedded_eigenvectors_orthonormal v hv hN.isHermitian)
    _ _ hM.eigenvalues_nonneg hN.eigenvalues_nonneg hspan hT hS hp hq]
  simp_rw [embedded_eigenvectors_overlap]

end

end SFLean.Full.W.ENW016
