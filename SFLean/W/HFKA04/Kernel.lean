module

public import SFLean.W.HFKA04.Scale

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.HFKA04

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem gaussian_scale (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (t : Defs.Paths.Duration) (x y : Euclidean ι) :
    gaussianDensity ι κ t (diagonalScale κ x) (diagonalScale κ y) =
      (scaleJacobian κ)⁻¹ * gaussianDensity ι (fun _ => 1) t x y := by
  have hf (i : ι) :
      Real.rpow (4 * Real.pi * κ i * t.val) (-1 / 2 : ℝ) =
        (Real.sqrt (κ i))⁻¹ * Real.rpow (4 * Real.pi * 1 * t.val) (-1 / 2 : ℝ) := by
    have ht := t.property
    simp only [Real.rpow_eq_pow]
    rw [show 4 * Real.pi * κ i * t.val = κ i * (4 * Real.pi * 1 * t.val) by ring,
      Real.mul_rpow (y := 4 * Real.pi * 1 * t.val) (hκ i).le (by positivity)]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (hκ i).le]
    congr 1
    norm_num
  have he (i : ι) :
      -((diagonalScale κ y) i - (diagonalScale κ x) i)^2 / (4 * κ i * t.val) =
        -(y i - x i)^2 / (4 * 1 * t.val) := by
    dsimp [diagonalScale]
    rw [← mul_sub, mul_pow, Real.sq_sqrt (hκ i).le]
    field_simp [(hκ i).ne', t.property.ne']
  simp only [gaussianDensity, hf, he]
  simp_rw [mul_assoc]
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  rfl

theorem pathWeight_scale (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Euclidean ι)) (V : Euclidean ι → ℝ)
    (t : Defs.Paths.Duration) (x y : Euclidean ι) (noise : ι → Defs.Paths.Noise) :
    pathWeight G V t (bridgePoint ι κ t (diagonalScale κ x) (diagonalScale κ y) noise) =
      pathWeight (scaledDomain κ G) (fun z => V (diagonalScale κ z)) t
        (bridgePoint ι (fun _ => 1) t x y noise) := by
  have hb := funext (SFLean.Full.W.HFKA.diagonalScale_bridge ι κ hκ t x y noise)
  rw [hb]
  rfl

theorem kernel_scale (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Euclidean ι)) (V : Euclidean ι → ℝ)
    (t : Defs.Paths.Duration) (x y : Euclidean ι) :
    euclideanKernel ι κ G V t (diagonalScale κ x) (diagonalScale κ y) =
      ((scaleJacobian κ)⁻¹ : ℂ) *
        euclideanKernel ι (fun _ => 1) (scaledDomain κ G)
          (fun z => V (diagonalScale κ z)) t x y := by
  unfold euclideanKernel
  simp_rw [gaussian_scale κ hκ, pathWeight_scale κ hκ]
  push_cast
  ring

end SFLean.Full.W.HFKA04
