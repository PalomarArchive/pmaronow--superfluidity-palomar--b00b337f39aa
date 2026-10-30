module

public import SFLean.W.HFKA.Geometry
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.HFKA04

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def scaleJacobian (κ : ι → ℝ) : ℝ := ∏ i, Real.sqrt (κ i)

omit [DecidableEq ι] in
theorem scaleJacobian_pos {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) :
    0 < scaleJacobian κ :=
  Finset.prod_pos (fun i _ => Real.sqrt_pos.2 (hκ i))

def scaleEquiv (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) : Euclidean ι ≃L[ℝ] Euclidean ι :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := diagonalScale κ
      invFun := fun x => WithLp.toLp 2 (fun i => (Real.sqrt (κ i))⁻¹ * x i)
      left_inv := by
        intro x
        ext i
        simp [diagonalScale, (Real.sqrt_pos.2 (hκ i)).ne']
      right_inv := by
        intro x
        ext i
        simp [diagonalScale, ← mul_assoc, (Real.sqrt_pos.2 (hκ i)).ne']
      map_add' := by
        intro x y
        ext i
        simp [diagonalScale, mul_add]
      map_smul' := by
        intro c x
        ext i
        simp [diagonalScale, mul_left_comm] }

omit [DecidableEq ι] in
@[simp] theorem scaleEquiv_apply (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (x : Euclidean ι) :
    scaleEquiv κ hκ x = diagonalScale κ x := rfl

omit [DecidableEq ι] in
@[simp] theorem scaleEquiv_symm_apply (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (x : Euclidean ι) (i : ι) :
    ((scaleEquiv κ hκ).symm x) i = (Real.sqrt (κ i))⁻¹ * x i := rfl

theorem scaleEquiv_basis (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (i : ι) :
    scaleEquiv κ hκ (EuclideanSpace.basisFun ι ℝ i) =
      Real.sqrt (κ i) • EuclideanSpace.basisFun ι ℝ i := by
  ext j
  by_cases h : i = j
  · subst j
    simp [diagonalScale]
  · simp [diagonalScale, EuclideanSpace.basisFun_apply, Ne.symm h]

theorem scaleEquiv_det (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) :
    LinearMap.det (scaleEquiv κ hκ).toLinearMap = scaleJacobian κ := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis]
  have h : LinearMap.toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis
      (EuclideanSpace.basisFun ι ℝ).toBasis (scaleEquiv κ hκ).toLinearMap =
        Matrix.diagonal (fun i => Real.sqrt (κ i)) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [LinearMap.toMatrix_apply, diagonalScale]
    · simp [LinearMap.toMatrix_apply, diagonalScale, h]
  rw [h, Matrix.det_diagonal]
  rfl

theorem scale_map_law (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) :
    Measure.map (diagonalScale κ) (euclideanLaw ι) =
      ENNReal.ofReal (scaleJacobian κ)⁻¹ • euclideanLaw ι := by
  have : IsAddHaarMeasure (euclideanLaw ι) :=
    isAddHaarMeasure_basis_addHaar _
  have h := map_linearMap_addHaar_eq_smul_addHaar (euclideanLaw ι)
    (f := (scaleEquiv κ hκ).toLinearMap)
    (by rw [scaleEquiv_det]; exact (scaleJacobian_pos hκ).ne')
  change Measure.map (diagonalScale κ) (euclideanLaw ι) = _ at h
  simpa only [scaleEquiv_det,
    abs_of_pos (inv_pos.2 (scaleJacobian_pos hκ)),
    ENNReal.ofReal_inv_of_pos (scaleJacobian_pos hκ)] using h

theorem scale_integral (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Euclidean ι → E) (_hf : Integrable f (euclideanLaw ι)) :
    ∫ x, f (diagonalScale κ x) ∂euclideanLaw ι =
      (scaleJacobian κ)⁻¹ • ∫ x, f x ∂euclideanLaw ι := by
  change (∫ x, f ((scaleEquiv κ hκ).toHomeomorph.toMeasurableEquiv x)
    ∂euclideanLaw ι) = _
  rw [← integral_map_equiv (scaleEquiv κ hκ).toHomeomorph.toMeasurableEquiv f,
    show (⇑(scaleEquiv κ hκ).toHomeomorph.toMeasurableEquiv) = diagonalScale κ from rfl,
    scale_map_law κ hκ, integral_smul_measure]
  rw [ENNReal.toReal_ofReal (inv_nonneg.2 (scaleJacobian_pos hκ).le)]

theorem scale_memLp {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i)
    {f : Euclidean ι → ℂ} (hf : MemLp f 2 (euclideanLaw ι)) :
    MemLp (fun x => f (diagonalScale κ x)) 2 (euclideanLaw ι) := by
  apply (scaleEquiv κ hκ).toHomeomorph.toMeasurableEquiv.memLp_map_measure_iff.mp
  rw [show (⇑(scaleEquiv κ hκ).toHomeomorph.toMeasurableEquiv) = diagonalScale κ from rfl,
    scale_map_law κ hκ]
  exact hf.smul_measure (by simp)

end SFLean.Full.W.HFKA04
