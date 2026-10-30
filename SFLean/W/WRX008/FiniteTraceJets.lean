module

public import SFLean.Full.Response.DerivativeNodes
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.ContDiff.Basic

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.W.WRX008

open scoped Matrix.Norms.Operator

theorem contDiff_trace_exp_smul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ContDiff ℝ 2 (fun s : ℝ => Matrix.trace (NormedSpace.exp (s • A))) := by
  have he : ContDiff ℝ 2 (NormedSpace.exp : Matrix (Fin d) (Fin d) ℂ → _) :=
    (show AnalyticOnNhd ℝ NormedSpace.exp Set.univ from
      fun x _ => NormedSpace.exp_analytic x).contDiff
  exact (Matrix.traceLinearMap (Fin d) ℝ ℂ).toContinuousLinearMap.contDiff.comp
    (he.comp (contDiff_id.smul contDiff_const))

theorem hasDerivAt_trace_exp_smul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => Matrix.trace (NormedSpace.exp (t • A)))
      (Matrix.trace (NormedSpace.exp (s • A) * A)) s := by
  exact (Matrix.traceLinearMap (Fin d) ℝ ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    s (hasDerivAt_exp_smul_const A s)

theorem hasDerivAt_deriv_trace_exp_smul_zero {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) :
    HasDerivAt (deriv (fun s : ℝ => Matrix.trace (NormedSpace.exp (s • A))))
      (Matrix.trace (A ^ 2)) 0 := by
  have hd : deriv (fun s : ℝ => Matrix.trace (NormedSpace.exp (s • A))) =
      fun s : ℝ => Matrix.trace (NormedSpace.exp (s • A) * A) :=
    funext fun s => (hasDerivAt_trace_exp_smul A s).deriv
  rw [hd]
  have h : HasDerivAt (fun s : ℝ => Matrix.trace (NormedSpace.exp (s • A) * A))
      (Matrix.trace ((NormedSpace.exp ((0 : ℝ) • A) * A) * A)) 0 :=
    (Matrix.traceLinearMap (Fin d) ℝ ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) ((hasDerivAt_exp_smul_const A (0 : ℝ)).mul_const A)
  simpa only [zero_smul, NormedSpace.exp_zero, one_mul, pow_two] using h

theorem FiniteTraceJetsStatement_holds : SFLean.Full.Response.FiniteTraceJetsStatement := by
  intro d P c
  have hf : (fun s : ℝ => Matrix.trace (NormedSpace.exp (((s : ℂ) * c) • P))) =
      fun s : ℝ => Matrix.trace (NormedSpace.exp (s • (c • P))) := by
    funext s
    rw [← algebraMap_smul ℂ s (c • P), smul_smul]
    rfl
  rw [hf]
  refine ⟨contDiff_trace_exp_smul (c • P), ?_, ?_⟩
  · simpa only [zero_smul, NormedSpace.exp_zero, one_mul, Matrix.trace_smul,
      smul_eq_mul] using hasDerivAt_trace_exp_smul (c • P) 0
  · simpa [smul_pow] using hasDerivAt_deriv_trace_exp_smul_zero (c • P)

end SFLean.Full.W.WRX008
