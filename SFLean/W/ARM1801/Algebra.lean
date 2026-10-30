module

public import SFLean.W.NIX027.FiberAlgebra
public import SFLean.Full.Contrib.ARM1801.Residuals

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace SFLean.Full.W.ARM1801

open SFLean.Full.Thermal.Energy

theorem sum_directions {j : ℕ} (f : Direction (j+1) → ℝ) :
    (∑ p, f p) = (∑ c : Fin 3, f (0,c)) +
      ∑ q : Direction j, f (q.1.succ,q.2) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_succ]
  congr 1
  exact (Fintype.sum_prod_type (fun q : Direction j => f (q.1.succ,q.2))).symm

theorem old_coordinate_energy {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (a : α → ℝ) (d : α → ℂ) (u v : ℂ)
    (ha : Integrable (fun y => a y ^ 2) μ)
    (hnorm : (∫ y, a y ^ 2 ∂μ) = 1) (hd : MemLp d 2 μ)
    (hc : Integrable (fun y => (a y : ℂ) * d y) μ)
    (hz : (∫ y, (a y : ℂ) * d y ∂μ) = 0) :
    (∫ y, ‖(a y : ℂ) * v + u * d y‖^2 ∂μ) =
      ‖v‖^2 + ‖u‖^2 * ∫ y, ‖d y‖^2 ∂μ := by
  simpa only [mul_one] using
    (SFLean.Full.W.NIX027.old_coordinate_integral μ a d (fun _ => 1) u v
      ha hnorm hd hc hz (fun _ => norm_one)).2

theorem scalar_coordinate_energy {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (a : α → ℝ) (v : ℂ) (hnorm : (∫ y, a y ^ 2 ∂μ) = 1) :
    (∫ y, ‖(a y : ℂ) * v‖^2 ∂μ) = ‖v‖^2 := by
  simp_rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [integral_mul_const, hnorm, one_mul]

end SFLean.Full.W.ARM1801
