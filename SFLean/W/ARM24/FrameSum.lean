module

public import SFLean.Full.Contrib.ARM.Insertion
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

noncomputable section
open scoped ENNReal BigOperators

namespace SFLean.Full.W.ARM24

theorem coefficients_frame_le {H G : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {ι κ : Type*} [Fintype κ] (u : ι → H) (A : κ → H →L[ℂ] G)
    (hu : Orthonormal ℂ u) (C : ℝ)
    (hframe : ∀ x : G, ∑ p, ‖(A p).adjoint x‖^2 ≤ C*‖x‖^2)
    (x : G) (hx : ‖x‖ = 1) :
    (∑' p, ∑' i, ENNReal.ofReal (‖inner ℂ x (A p (u i))‖^2)) ≤
      ENNReal.ofReal C := by
  have hp (p : κ) :
      (∑' i, ENNReal.ofReal (‖inner ℂ x (A p (u i))‖^2)) ≤
        ENNReal.ofReal (‖(A p).adjoint x‖^2) := by
    simp_rw [← (A p).adjoint_inner_left, norm_inner_symm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _)
      (hu.inner_products_summable ((A p).adjoint x))]
    exact ENNReal.ofReal_le_ofReal (hu.tsum_inner_products_le _)
  calc
    _ ≤ ∑' p, ENNReal.ofReal (‖(A p).adjoint x‖^2) := ENNReal.tsum_le_tsum hp
    _ = ENNReal.ofReal (∑ p, ‖(A p).adjoint x‖^2) := by
      rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg (fun p _ => sq_nonneg _)]
    _ ≤ ENNReal.ofReal C := by
      apply ENNReal.ofReal_le_ofReal
      simpa only [hx, one_pow, mul_one] using hframe x

theorem weighted_frame_le {ι κ ρ : Type*} (w : ρ → ℝ≥0∞)
    (c : κ → ι → ρ → ℝ≥0∞) (C : ℝ≥0∞)
    (hframe : ∀ r, (∑' p, ∑' i, c p i r) ≤ C) :
    (∑' p, ∑' i, ∑' r, w r * c p i r) ≤ C * (∑' r, w r) := by
  calc
    _ = ∑' p, ∑' r, ∑' i, w r * c p i r :=
      tsum_congr fun _ => ENNReal.tsum_comm
    _ = ∑' r, ∑' p, ∑' i, w r * c p i r := ENNReal.tsum_comm
    _ = ∑' r, w r * (∑' p, ∑' i, c p i r) := by
      simp_rw [ENNReal.tsum_mul_left]
    _ ≤ ∑' r, w r * C :=
      ENNReal.tsum_le_tsum fun r => mul_le_mul_right (hframe r) (w r)
    _ = C * (∑' r, w r) := by rw [ENNReal.tsum_mul_right, mul_comm]

end SFLean.Full.W.ARM24
