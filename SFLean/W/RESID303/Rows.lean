module

public import SFLean.Full.Contrib.RESID303.Energy

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID303
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.CFD23

theorem projectedHalfKernel_star (p : Parameters) (h : HeatKernelData p.geometry)
    (n : ℕ) (W : Point → ℝ) (b : Bool) (X Y : Config (n+1)) :
    star (projectedHalfKernel p h n W b X Y) = projectedHalfKernel p h n W b X Y := by
  cases b <;> exact Complex.conj_ofReal _

theorem projectedRow_coe (p : Parameters) (h : HeatKernelData p.geometry)
    (n : ℕ) (W : Point → ℝ) (b : Bool) (X : Config (n+1))
    (hLp : MemLp (projectedHalfKernel p h n W b X) 2 (configLaw p.geometry (n+1))) :
    projectedRow p h n W b X =ᵐ[configLaw p.geometry (n+1)]
      projectedHalfKernel p h n W b X := by
  simp only [projectedRow, hLp, ↓reduceDIte]
  exact hLp.coeFn_toLp

theorem projectedRow_inner (p : Parameters) (h : HeatKernelData p.geometry)
    (n : ℕ) (W : Point → ℝ) (b : Bool) (X : Config (n+1))
    (hLp : MemLp (projectedHalfKernel p h n W b X) 2 (configLaw p.geometry (n+1)))
    (f : Scalar p.geometry (n+1)) :
    inner ℂ (projectedRow p h n W b X) f =
      ∫ Y, projectedHalfKernel p h n W b X Y * f Y ∂configLaw p.geometry (n+1) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [projectedRow_coe p h n W b X hLp] with Y hY
  simp only [RCLike.inner_apply, hY, starRingEnd_apply, projectedHalfKernel_star, mul_comm]

theorem projectedRow_mul_integrable (p : Parameters) (h : HeatKernelData p.geometry)
    (n : ℕ) (W : Point → ℝ) (b : Bool) (X : Config (n+1))
    (hLp : MemLp (projectedHalfKernel p h n W b X) 2 (configLaw p.geometry (n+1)))
    (f : Scalar p.geometry (n+1)) :
    Integrable (fun Y => projectedHalfKernel p h n W b X Y * f Y)
      (configLaw p.geometry (n+1)) := by
  apply (L2.integrable_inner (projectedRow p h n W b X) f).congr
  filter_upwards [projectedRow_coe p h n W b X hLp] with Y hY
  simp only [RCLike.inner_apply, hY, starRingEnd_apply, projectedHalfKernel_star, mul_comm]

theorem projected_coefficient_of_action (p : Parameters) (h : HeatKernelData p.geometry)
    (n : ℕ) (W : Point → ℝ) (b : Bool)
    (hLp : ∀ X, MemLp (projectedHalfKernel p h n W b X) 2 (configLaw p.geometry (n+1)))
    (f : Scalar p.geometry (n+1)) (e : ℝ)
    (ha : ∀ᵐ X ∂configLaw p.geometry (n+1),
      (∫ Y, projectedHalfKernel p h n W b X Y * f Y ∂configLaw p.geometry (n+1)) =
        (Real.exp (-e/(2*p.T)) : ℂ) * f X) :
    ∀ᵐ X ∂configLaw p.geometry (n+1),
      ‖inner ℂ (projectedRow p h n W b X) f‖ ^ 2 =
        Real.exp (-e/(2*p.T)) ^ 2 * ‖f X‖ ^ 2 := by
  filter_upwards [ha] with X hX
  rw [projectedRow_inner p h n W b X (hLp X), hX, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

end SFLean.Full.W.RESID303
