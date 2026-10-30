module

public import SFLean.W.ARM18.Measure
public import SFLean.Full.Contrib.ARM18.KineticFiber

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ARM18

open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.ARM18

theorem pointKinetic_integrable {g : Geometry} {j : ℕ} (u : Jet g j) :
    Integrable (pointKinetic u) (configLaw g j) := by
  exact integrable_finsetSum _ fun p _ =>
    (Lp.memLp (u.2 p)).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)

theorem integral_pointKinetic {g : Geometry} {j : ℕ} (u : Jet g j) :
    (∫ X, pointKinetic u X ∂configLaw g j) = kinetic u := by
  change (∫ X, ∑ p : Direction j, ‖u.2 p X‖^2 ∂configLaw g j) =
    ∑ p : Direction j, ‖u.2 p‖^2
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun p _ => scalar_norm_sq_integral (u.2 p)
  · intro p _
    exact (Lp.memLp (u.2 p)).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)

theorem fiberSquare_integrable {L : OAI.HardSphere.Length} {j : ℕ}
    (v : Scalar (.torus L) (j+1)) :
    Integrable (fun X => ∫ y, ‖v (Fin.cons y X)‖^2 ∂pointLaw (.torus L))
      (configLaw (.torus L) j) := by
  letI := torusPointFinite L
  letI := torusConfigFinite L j
  exact (integrable_cons
    ((Lp.memLp v).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0))).integral_prod_left

theorem fiberKinetic_integrable {L : OAI.HardSphere.Length} {j : ℕ}
    (v : Jet (.torus L) (j+1)) :
    Integrable (fiberKinetic v) (configLaw (.torus L) j) := by
  exact integrable_finsetSum _ fun p _ => fiberSquare_integrable (v.2 p)

theorem integral_fiberKinetic {L : OAI.HardSphere.Length} {j : ℕ}
    (v : Jet (.torus L) (j+1)) :
    (∫ X, fiberKinetic v X ∂configLaw (.torus L) j) = kinetic v := by
  change (∫ X, ∑ p : Direction (j+1), ∫ y, ‖v.2 p (Fin.cons y X)‖^2
    ∂pointLaw (.torus L) ∂configLaw (.torus L) j) = ∑ p : Direction (j+1), ‖v.2 p‖^2
  rw [integral_finsetSum _ (fun p _ => fiberSquare_integrable (v.2 p))]
  apply Finset.sum_congr rfl
  intro p _
  rw [← scalar_norm_sq_integral (v.2 p)]
  exact (integral_cons
    ((Lp.memLp (v.2 p)).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0))).symm

theorem kinetic_identity_of_fiber_identity {L : OAI.HardSphere.Length} {j : ℕ}
    {r : ℝ} {w : Orbital} {u : Jet (.torus L) j} {v : Jet (.torus L) (j+1)}
    (he : ∀ᵐ X ∂configLaw (.torus L) j,
      fiberKinetic v X = pointKinetic u X +
        ‖u.1 X‖^2 * orbitalFiberEnergy (.torus L) r w X) :
    Integrable (fun X => ‖u.1 X‖^2 * orbitalFiberEnergy (.torus L) r w X)
        (configLaw (.torus L) j) ∧
      kinetic v = kinetic u +
        ∫ X, ‖u.1 X‖^2 * orbitalFiberEnergy (.torus L) r w X ∂configLaw (.torus L) j := by
  have hw : Integrable (fun X => ‖u.1 X‖^2 * orbitalFiberEnergy (.torus L) r w X)
      (configLaw (.torus L) j) := by
    apply ((fiberKinetic_integrable v).sub (pointKinetic_integrable u)).congr
    filter_upwards [he] with X hX
    dsimp only [Pi.sub_apply]
    linarith
  refine ⟨hw, ?_⟩
  rw [← integral_fiberKinetic v, integral_congr_ae he,
    integral_add (pointKinetic_integrable u) hw, integral_pointKinetic]

theorem kinetic_bound_of_fiber_identity {L : OAI.HardSphere.Length} {j : ℕ}
    {r C k : ℝ} {w : Orbital} {u : Jet (.torus L) j}
    {v : Jet (.torus L) (j+1)}
    (he : ∀ᵐ X ∂configLaw (.torus L) j,
      fiberKinetic v X = pointKinetic u X +
        ‖u.1 X‖^2 * orbitalFiberEnergy (.torus L) r w X)
    (hbound : ∀ᵐ X ∂configLaw (.torus L) j, u.1 X ≠ 0 →
      orbitalFiberEnergy (.torus L) r w X ≤ C*(w.cost+w.bound*k*r)) :
    kinetic v ≤ kinetic u+C*(w.cost+w.bound*k*r)*‖u.1‖^2 := by
  obtain ⟨hi, heq⟩ := kinetic_identity_of_fiber_identity he
  have hs := (Lp.memLp u.1).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hb : (∫ X, ‖u.1 X‖^2 * orbitalFiberEnergy (.torus L) r w X
      ∂configLaw (.torus L) j) ≤ C*(w.cost+w.bound*k*r)*‖u.1‖^2 := by
    calc
      _ ≤ ∫ X, ‖u.1 X‖^2 * (C*(w.cost+w.bound*k*r))
          ∂configLaw (.torus L) j := by
        apply integral_mono_ae hi (hs.mul_const _)
        filter_upwards [hbound] with X hX
        by_cases hz : u.1 X = 0
        · simp [hz]
        · exact mul_le_mul_of_nonneg_left (hX hz) (sq_nonneg _)
      _ = _ := by rw [integral_mul_const, scalar_norm_sq_integral, mul_comm]
  rw [heq]
  linarith

end SFLean.Full.W.ARM18
