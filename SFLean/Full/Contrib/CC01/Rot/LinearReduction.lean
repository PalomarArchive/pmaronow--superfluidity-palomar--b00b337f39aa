module

public import SFLean.Full.Contrib.CC01.Rot.EndpointGradient

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.CC01.Rot
open SFLean.Full.Defs SFLean.Full.Magnetic SFLean.Full.W

def coefficientMultiplier (p : Problem) (d : Paths.Direction p.N) : Hilbert p →L[ℂ] Hilbert p :=
  OAI.L2Multiplier.clm (fun X => (coefficient p X d : ℂ)) (MGX048.coefficient_memLp_top p d)

theorem weightedEndpoint_memLp {p : Problem} {f : State p → ℂ} (hf : Test p f) (t : ℝ) :
    MemLp (fun X => ∑ d : Paths.Direction p.N,
      (coefficient p X d : ℂ)*endpointFirstAverage p d t f X) 2 (Operators.torusLaw p.N p.M) :=
  memLp_finsetSum Finset.univ fun d _ =>
    (MGX048.coefficient_memLp_top p d).fun_mul (endpointFirstAverage_memLp hf d t)

theorem weightedEndpoint_toL2 {p : Problem} {f : State p → ℂ} (hf : Test p f) (t : ℝ) :
    toL2 (Operators.torusLaw p.N p.M) (fun X => ∑ d : Paths.Direction p.N,
      (coefficient p X d : ℂ)*endpointFirstAverage p d t f X) =
      ∑ d : Paths.Direction p.N, coefficientMultiplier p d
        (toL2 (Operators.torusLaw p.N p.M) (endpointFirstAverage p d t f)) := by
  have he : (fun X => ∑ d : Paths.Direction p.N,
      (coefficient p X d : ℂ)*endpointFirstAverage p d t f X) =
      ∑ d : Paths.Direction p.N, (fun X => (coefficient p X d : ℂ)*endpointFirstAverage p d t f X) := by
    funext X
    simp only [Finset.sum_apply]
  rw [he, MGX048.toL2_sum]
  · apply Finset.sum_congr rfl
    intro d _
    exact (MGX048.multiplier_toL2 (MGX048.coefficient_memLp_top p d)
      (endpointFirstAverage_memLp hf d t)).symm
  · exact fun d _ => (MGX048.coefficient_memLp_top p d).fun_mul (endpointFirstAverage_memLp hf d t)

theorem linearPhase_toL2_split {p : Problem} {f : State p → ℂ} (hf : Test p f)
    {t : ℝ} (ht : 0 < t) :
    toL2 (Operators.torusLaw p.N p.M) (phaseAverage p 1 t f) =
      (2*t) • toL2 (Operators.torusLaw p.N p.M) (centralAverage p t f) +
      Real.sqrt (2*t) • ∑ d : Paths.Direction p.N, coefficientMultiplier p d
        (toL2 (Operators.torusLaw p.N p.M) (endpointFirstAverage p d t f)) := by
  rw [linearPhase_split hf ht,
    MGX048.toL2_add ((centralAverage_memLp hf t).const_smul (2*t))
      ((weightedEndpoint_memLp hf t).const_smul (Real.sqrt (2*t))),
    MGX048.toL2_real_smul (centralAverage_memLp hf t),
    MGX048.toL2_real_smul (weightedEndpoint_memLp hf t), weightedEndpoint_toL2 hf t]

theorem drift_toL2 {p : Problem} {f : State p → ℂ} (hf : Test p f) :
    toL2 (Operators.torusLaw p.N p.M) (magneticDrift p f) =
      ∑ d : Paths.Direction p.N, coefficientMultiplier p d
        ((2 : ℂ) • toL2 (Operators.torusLaw p.N p.M) (Operators.torusDerivative p.N p.M f d)) := by
  have hm (d : Paths.Direction p.N) : MemLp (fun X => (coefficient p X d : ℂ)*
      Operators.torusDerivative p.N p.M f d X) 2 (Operators.torusLaw p.N p.M) :=
    (MGX048.coefficient_memLp_top p d).fun_mul (MGX048.derivative_memLp hf d)
  have he : magneticDrift p f = (2 : ℂ) •
      ∑ d : Paths.Direction p.N, (fun X => (coefficient p X d : ℂ)*Operators.torusDerivative p.N p.M f d X) := by
    funext X
    simp only [magneticDrift, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [he, toL2_complex_smul (memLp_finsetSum' Finset.univ (fun d _ => hm d)),
    MGX048.toL2_sum Finset.univ _ (fun d _ => hm d), Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [map_smul]
  congr 1
  exact (MGX048.multiplier_toL2 (MGX048.coefficient_memLp_top p d)
    (MGX048.derivative_memLp hf d)).symm

theorem linearPhaseLimit_of_endpointGradient (hgradient : EndpointGradientLimitStatement) :
    LinearPhaseLimitStatement := by
  intro p hp f hf
  have hsum := tendsto_finsetSum Finset.univ (fun d _ =>
    ((coefficientMultiplier p d).continuous.tendsto _).comp (hgradient p hp f hf d))
  simp only [Function.comp_def, ContinuousLinearMap.map_smul_of_tower] at hsum
  have h := ((centralAverage_toL2_zero hf).const_smul (2 : ℝ)).add hsum
  simp only [smul_zero, zero_add] at h
  rw [drift_toL2 hf]
  simp only [map_smul]
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htne : t ≠ 0 := ne_of_gt ht
  rw [linearPhase_toL2_split hf ht, smul_add, smul_smul, smul_smul]
  have hc : t⁻¹*(2*t) = 2 := by field_simp
  rw [hc, ← Finset.smul_sum]
  congr 1
  rw [div_eq_mul_inv, mul_comm]

theorem gaussianTaylorLimit_of_endpointGradient (hgradient : EndpointGradientLimitStatement) :
    GaussianTaylorLimitStatement :=
  gaussianTaylorLimit_of_linear_and_covariance (linearPhaseLimit_of_endpointGradient hgradient)
    endpointPhaseCovariance_holds

theorem squarePhaseLimit_holds : SquarePhaseLimitStatement :=
  squarePhaseLimit_of_covariance endpointPhaseCovariance_holds

end SFLean.Full.Contrib.CC01.Rot
