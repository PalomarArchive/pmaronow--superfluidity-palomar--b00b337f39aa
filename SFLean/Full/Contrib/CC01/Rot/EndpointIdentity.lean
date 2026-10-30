module

public import SFLean.Full.Contrib.CC01.Rot.LinearReduction

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.CC01.Rot
open SFLean.Full.Defs SFLean.Full.Magnetic SFLean.Full.W

/-- The sole remaining input: Gaussian integration by parts in one endpoint coordinate. -/
def EndpointFirstMomentIdentityStatement : Prop :=
  ∀ p, Regular p → ∀ f, Test p f → ∀ (d : Paths.Direction p.N) (t : ℝ), 0 < t →
    endpointFirstAverage p d t f = Real.sqrt (2*t) •
      MGX048.endpointAverage p t (Operators.torusDerivative p.N p.M f d)

theorem derivative_freeTest {p : Problem} {f : State p → ℂ} (hf : Test p f)
    (d : Paths.Direction p.N) : Test (freeProblem p) (Operators.torusDerivative p.N p.M f d) :=
  ⟨MGX048.derivative_smooth hf d, HasCompactSupport.of_compactSpace _, subset_univ _⟩

theorem endpointGradient_of_identity (hidentity : EndpointFirstMomentIdentityStatement) :
    EndpointGradientLimitStatement := by
  intro p hp f hf d
  have hd := derivative_freeTest hf d
  have h := (MGX048.endpoint_tendsto hd).const_smul (2 : ℂ)
  change Tendsto (fun t : ℝ => (2 : ℂ) • toL2 (Operators.torusLaw p.N p.M)
    (MGX048.endpointAverage p t (Operators.torusDerivative p.N p.M f d))) (𝓝[>] 0)
    (𝓝 ((2 : ℂ) • toL2 (Operators.torusLaw p.N p.M) (Operators.torusDerivative p.N p.M f d))) at h
  have hm (t : ℝ) : MemLp (MGX048.endpointAverage p t (Operators.torusDerivative p.N p.M f d))
      2 (Operators.torusLaw p.N p.M) := MGX048.endpointAverage_memLp hd t
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htpos : 0 < t := ht
  have htne : t ≠ 0 := ne_of_gt htpos
  rw [hidentity p hp f hf d t ht,
    MGX048.toL2_real_smul (hm t), smul_smul]
  have hs : Real.sqrt (2*t)/t * Real.sqrt (2*t) = 2 := by
    rw [div_mul_eq_mul_div, ← pow_two, Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) htpos.le)]
    field_simp
  rw [hs, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

theorem gaussianTaylorLimit_of_endpointIdentity (hidentity : EndpointFirstMomentIdentityStatement) :
    GaussianTaylorLimitStatement :=
  gaussianTaylorLimit_of_endpointGradient (endpointGradient_of_identity hidentity)

end SFLean.Full.Contrib.CC01.Rot
