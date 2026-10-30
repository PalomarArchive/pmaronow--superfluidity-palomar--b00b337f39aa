module

public import SFLean.W.CC01.Rot.ProductResample

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CC01.Rot
open SFLean.Full.Defs SFLean.Full.Magnetic
open SFLean.Full.Contrib.CC01.Rot

/-- The projected free endpoint as a function of the real endpoint coordinates. -/
def endpointConfig (p : Problem) (t : ℝ) (X : State p) (z : Paths.Direction p.N → ℝ) : State p :=
  fun i c => ((Paths.representative p.N p.M X i c + Real.sqrt (2*t)*z (i,c) : ℝ) : AddCircle p.M.val)

theorem endpointConfig_continuous (p : Problem) (t : ℝ) (X : State p) :
    Continuous (endpointConfig p t X) := by
  unfold endpointConfig
  fun_prop

theorem endpointConfig_path (p : Problem) (t : ℝ) (X : State p)
    (w : Paths.Direction p.N → C(Paths.Time, ℝ)) :
    endpointConfig p t X (fun d => w d Paths.oneTime) =
      Paths.projectConfiguration p.N p.M (liftedFreePath p t X w Paths.oneTime) := rfl

theorem endpointConfig_line (p : Problem) (t : ℝ) (X : State p)
    (z : Paths.Direction p.N → ℝ) (d : Paths.Direction p.N) (r : ℝ) :
    endpointConfig p t X (Function.update z d r) =
      OAI.HardSphere.coordinateLine (endpointConfig p t X (Function.update z d 0)) d
        ((Real.sqrt (2*t)*r : ℝ) : AddCircle p.M.val) := by
  classical
  ext i c
  by_cases hd : (i,c) = d
  · rcases d with ⟨j,k⟩
    rcases Prod.mk.inj hd with ⟨rfl,rfl⟩
    simp only [endpointConfig, Function.update_self, OAI.HardSphere.coordinateLine,
      Pi.add_apply, Pi.single_eq_same, mul_zero, add_zero]
    exact AddCircle.coe_add p.M.val _ _
  · have hs : (Pi.single d.1 (Pi.single d.2
        ((Real.sqrt (2*t)*r : ℝ) : AddCircle p.M.val)) : State p) i c = 0 := by
      by_cases hi : i = d.1
      · subst i
        have hc : c ≠ d.2 := fun hc => hd (Prod.ext rfl hc)
        simp [hc]
      · simp [hi]
    simp only [endpointConfig, Function.update_of_ne hd, OAI.HardSphere.coordinateLine,
      Pi.add_apply, hs, add_zero]

theorem fiber_derivative {p : Problem} {f : State p → ℂ} (hf : Test p f)
    (t : ℝ) (X : State p) (z : Paths.Direction p.N → ℝ) (d : Paths.Direction p.N) (r : ℝ) :
    HasDerivAt (fun s : ℝ => f (endpointConfig p t X (Function.update z d s)))
      ((Real.sqrt (2*t) : ℂ) * Operators.torusDerivative p.N p.M f d
        (endpointConfig p t X (Function.update z d r))) r := by
  have h := (OAI.HardSphere.hasDerivAt_coordinateLine (hf.1.differentiable (by simp))
    (endpointConfig p t X (Function.update z d 0)) d (Real.sqrt (2*t)*r)).scomp r
      ((hasDerivAt_id r).const_mul (Real.sqrt (2*t)))
  simp only [Function.comp_def, ← endpointConfig_line, mul_one] at h
  change HasDerivAt (fun s : ℝ => f (endpointConfig p t X (Function.update z d s)))
    (Real.sqrt (2*t) • Operators.torusDerivative p.N p.M f d
      (endpointConfig p t X (Function.update z d r))) r at h
  simpa only [RCLike.real_smul_eq_coe_mul, RCLike.ofReal_eq_complex_ofReal] using h

theorem fiber_stein {p : Problem} {f : State p → ℂ} (hf : Test p f)
    (t : ℝ) (X : State p) (z : Paths.Direction p.N → ℝ) (d : Paths.Direction p.N) :
    (∫ w : C(Paths.Time, ℝ), (w Paths.oneTime : ℂ) *
      f (endpointConfig p t X (Function.update z d (w Paths.oneTime))) ∂Paths.wiener) =
      (Real.sqrt (2*t) : ℂ) * ∫ w : C(Paths.Time, ℝ),
        Operators.torusDerivative p.N p.M f d
          (endpointConfig p t X (Function.update z d (w Paths.oneTime))) ∂Paths.wiener := by
  let fc : C(State p, ℂ) := ⟨f, SFLean.Full.W.MGX048.test_continuous hf⟩
  let fd : C(State p, ℂ) := ⟨Operators.torusDerivative p.N p.M f d,
    OAI.HardSphere.continuous_coordDerivative hf.1 d⟩
  have hc : Continuous (fun r : ℝ => endpointConfig p t X (Function.update z d r)) :=
    (endpointConfig_continuous p t X).comp
      ((continuous_const : Continuous (fun _ : ℝ => z)).update d continuous_id)
  have h := wiener_endpoint_stein (fiber_derivative hf t X z d)
    (measurable_const.mul (fd.continuous.comp hc).measurable)
    (fun r => ContinuousMap.norm_coe_le_norm fc _)
    (fun r => (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm fd _) (norm_nonneg _)))
  exact h.trans (integral_const_mul _ _)

end SFLean.Full.W.CC01.Rot
