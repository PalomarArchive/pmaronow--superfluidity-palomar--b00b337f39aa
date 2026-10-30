module

public import SFLean.W.DEDUP06.FiberAlgebra
public import SFLean.W.ARM18.Kinetic

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.DEDUP06

open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.ARM18

theorem fiberSquare_integrable {g : Geometry} {j : ℕ} (v : Scalar g (j+1)) :
    Integrable (fun X => ∫ y, ‖v (Fin.cons y X)‖^2 ∂pointLaw g) (configLaw g j) := by
  let _ := THW008.pointLaw_sigmaFinite g
  let _ := THW008.configLaw_sigmaFinite g j
  exact (integrable_cons
    ((Lp.memLp v).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0))).integral_prod_left

theorem fiberKinetic_integrable {g : Geometry} {j : ℕ} (v : Jet g (j+1)) :
    Integrable (fiberKinetic v) (configLaw g j) :=
  integrable_finsetSum _ fun p _ => fiberSquare_integrable (v.2 p)

theorem integral_fiberKinetic {g : Geometry} {j : ℕ} (v : Jet g (j+1)) :
    (∫ X, fiberKinetic v X ∂configLaw g j) = kinetic v := by
  change (∫ X, ∑ p : Direction (j+1), ∫ y, ‖v.2 p (Fin.cons y X)‖^2
    ∂pointLaw g ∂configLaw g j) = ∑ p : Direction (j+1), ‖v.2 p‖^2
  rw [integral_finsetSum _ (fun p _ => fiberSquare_integrable (v.2 p))]
  apply Finset.sum_congr rfl
  intro p _
  rw [← ARM18.scalar_norm_sq_integral (v.2 p)]
  exact (integral_cons
    ((Lp.memLp (v.2 p)).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0))).symm

theorem kinetic_bound_of_fiber_bound {g : Geometry} {j : ℕ}
    {u : Jet g j} {v : Jet g (j+1)} (B : ℝ)
    (hb : ∀ᵐ X ∂configLaw g j,
      fiberKinetic v X ≤ pointKinetic u X + B * ‖u.1 X‖^2) :
    kinetic v ≤ kinetic u + B * ‖u.1‖^2 := by
  have hs := (Lp.memLp u.1).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  calc
    _ = ∫ X, fiberKinetic v X ∂configLaw g j := (integral_fiberKinetic v).symm
    _ ≤ ∫ X, pointKinetic u X + B * ‖u.1 X‖^2 ∂configLaw g j :=
      integral_mono_ae (fiberKinetic_integrable v)
        ((ARM18.pointKinetic_integrable u).add (hs.const_mul B)) hb
    _ = _ := by
      rw [integral_add (ARM18.pointKinetic_integrable u) (hs.const_mul B),
        integral_const_mul, ARM18.integral_pointKinetic, ARM18.scalar_norm_sq_integral]

end SFLean.Full.W.DEDUP06
