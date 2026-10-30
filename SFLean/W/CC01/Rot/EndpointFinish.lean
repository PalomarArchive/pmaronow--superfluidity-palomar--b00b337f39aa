module

public import SFLean.W.CC01.Rot.TorusFiber
public import SFLean.W.CC01.Rot.GaussianResidual

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CC01.Rot
open SFLean.Full.Defs SFLean.Full.Magnetic
open SFLean.Full.Contrib.CC01.Rot

theorem endpoint_coordinates_update (p : Problem) (d : Paths.Direction p.N)
    (w : Paths.Direction p.N → C(Paths.Time, ℝ)) (y : C(Paths.Time, ℝ)) :
    (fun e => (Function.update w d y) e Paths.oneTime) =
      Function.update (fun e => w e Paths.oneTime) d (y Paths.oneTime) := by
  classical
  funext e
  by_cases he : e = d <;> simp [he]

theorem endpointFirstMomentIdentity_holds : EndpointFirstMomentIdentityStatement := by
  intro p _hp f hf d t _ht
  funext X
  letI := SFLean.Full.W.MGX013.wiener_probability
  letI := SFLean.Full.W.MGX047.probability_coordinateWiener p.N
  let F := fun w : Paths.Direction p.N → C(Paths.Time, ℝ) =>
    (w d Paths.oneTime : ℂ) * f (endpointConfig p t X (fun e => w e Paths.oneTime))
  let G := fun w : Paths.Direction p.N → C(Paths.Time, ℝ) =>
    Operators.torusDerivative p.N p.M f d (endpointConfig p t X (fun e => w e Paths.oneTime))
  have hF : Integrable F (coordinateWiener p.N) := by
    simpa only [F, endpointConfig_path] using endpointFirstIntegrand_integrable hf d t X
  have htest : MemLp (fun w => Operators.torusDerivative p.N p.M f d
      (Paths.projectConfiguration p.N p.M (liftedFreePath p t X w Paths.oneTime)))
      2 (coordinateWiener p.N) := endpointTest_memLp (derivative_freeTest hf d) t X
  have hG : Integrable G (coordinateWiener p.N) := by
    simpa only [G, endpointConfig_path] using htest.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hresF : (∫ w, F w ∂coordinateWiener p.N) =
      ∫ w, ∫ y, F (Function.update w d y) ∂Paths.wiener ∂coordinateWiener p.N :=
    integral_resample Paths.wiener d hF
  have hresG : (∫ w, G w ∂coordinateWiener p.N) =
      ∫ w, ∫ y, G (Function.update w d y) ∂Paths.wiener ∂coordinateWiener p.N :=
    integral_resample Paths.wiener d hG
  change (∫ w, F w ∂coordinateWiener p.N) =
    (Real.sqrt (2*t) : ℂ) * (∫ w, G w ∂coordinateWiener p.N)
  rw [hresF, hresG, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun w => by
    simpa only [F, G, Function.update_self, endpoint_coordinates_update] using
      fiber_stein hf t X (fun e => w e Paths.oneTime) d

theorem endpointGradientLimit_holds : SFLean.Full.Contrib.CC01.Rot.EndpointGradientLimitStatement :=
  endpointGradient_of_identity endpointFirstMomentIdentity_holds

theorem gaussianTaylorLimit_holds : SFLean.Full.Contrib.CC01.Rot.GaussianTaylorLimitStatement :=
  SFLean.Full.Contrib.CC01.Rot.gaussianTaylorLimit_of_endpointGradient endpointGradientLimit_holds

end SFLean.Full.W.CC01.Rot

namespace SFLean.Full.W.CC01

theorem ContainerRotatingDiagonalTraceStatementV2_holds :
    SFLean.Full.Fix2.OP.ContainerRotatingDiagonalTraceStatementV2 :=
  Rot.rotating_trace_of_endpointGradient Rot.endpointGradientLimit_holds

end SFLean.Full.W.CC01
