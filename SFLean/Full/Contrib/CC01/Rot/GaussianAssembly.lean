module

public import SFLean.Full.Contrib.CC01.Rot.PhaseMoments

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.CC01.Rot
open SFLean.Full.Defs SFLean.Full.Magnetic SFLean.Full.W

attribute [local irreducible] freePhase liftedFreePath coordinateWiener

theorem toL2_complex_smul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) (c : ℂ) :
    toL2 μ (c • f) = c • toL2 μ f := by
  rw [MGX048.toL2_eq_toLp (hf.const_smul c), MGX048.toL2_eq_toLp hf,
    MemLp.toLp_const_smul]

theorem quadraticAverage_split {p : Problem} {f : State p → ℂ} (hf : Test p f)
    {t : ℝ} (ht : 0 < t) :
    quadraticAverage p t f = MGX048.endpointAverage p t f -
      Complex.I • phaseAverage p 1 t f - (1/2 : ℂ) • phaseAverage p 2 t f -
      t • (fun X => (p.potential X : ℂ) * MGX048.endpointAverage p t f X) := by
  funext X
  letI := MGX047.probability_coordinateWiener p.N
  let fc : C(State p, ℂ) := ⟨f, MGX048.test_continuous hf⟩
  have hF : Integrable (fun w => f (Paths.projectConfiguration p.N p.M
      (liftedFreePath p t X w Paths.oneTime))) (coordinateWiener p.N) :=
    Integrable.of_bound (((MGX048.test_continuous hf).measurable.comp
      (MGX047.measurable_endpoint p t)).comp
      ((measurable_const (a := X)).prodMk measurable_id)).aestronglyMeasurable ‖fc‖
      (Eventually.of_forall (fun w => ContinuousMap.norm_coe_le_norm fc _))
  have h1 := phaseIntegrand_integrable hf (Or.inl rfl : 1 = 1 ∨ 1 = 2) ht X
  have h2 := phaseIntegrand_integrable hf (Or.inr rfl : 2 = 1 ∨ 2 = 2) ht X
  simp only [pow_one] at h1
  unfold quadraticAverage
  calc
    _ = ∫ w, f (Paths.projectConfiguration p.N p.M (liftedFreePath p t X w Paths.oneTime)) -
        Complex.I * ((freePhase p t X w : ℂ) *
          f (Paths.projectConfiguration p.N p.M (liftedFreePath p t X w Paths.oneTime))) -
        (1/2 : ℂ) * ((freePhase p t X w : ℂ)^2 *
          f (Paths.projectConfiguration p.N p.M (liftedFreePath p t X w Paths.oneTime))) -
        ((t*p.potential X : ℝ) : ℂ) *
          f (Paths.projectConfiguration p.N p.M (liftedFreePath p t X w Paths.oneTime))
          ∂coordinateWiener p.N := by
      apply integral_congr_ae
      exact Eventually.of_forall fun w => by ring
    _ = _ := by
      have hs3 := integral_sub ((hF.sub (h1.const_mul Complex.I)).sub
        (h2.const_mul (1/2))) (hF.const_mul ((t*p.potential X : ℝ) : ℂ))
      have hs2 := integral_sub (hF.sub (h1.const_mul Complex.I)) (h2.const_mul (1/2))
      have hs1 := integral_sub hF (h1.const_mul Complex.I)
      simp only [Pi.sub_apply] at hs3 hs2 hs1
      rw [hs3, hs2, hs1]
      simp only [integral_const_mul, phaseAverage, MGX048.endpointAverage,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pow_one,
        RCLike.real_smul_eq_coe_mul, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_mul]
      ring

theorem quadraticApprox_split {p : Problem} {f : State p → ℂ}
    (hp : Regular p) (hf : Test p f) {t : ℝ} (ht : 0 < t) :
    quadraticApprox p t f = toL2 (Operators.torusLaw p.N p.M) (MGX048.endpointAverage p t f) -
      Complex.I • toL2 (Operators.torusLaw p.N p.M) (phaseAverage p 1 t f) -
      (1/2 : ℂ) • toL2 (Operators.torusLaw p.N p.M) (phaseAverage p 2 t f) -
      t • toL2 (Operators.torusLaw p.N p.M)
        (fun X => (p.potential X : ℂ) * MGX048.endpointAverage p t f X) := by
  have hF := MGX048.endpointAverage_memLp hf t
  have h1 := phaseAverage_memLp hf (Or.inl rfl : 1 = 1 ∨ 1 = 2) ht
  have h2 := phaseAverage_memLp hf (Or.inr rfl : 2 = 1 ∨ 2 = 2) ht
  have hV : MemLp (fun X => (p.potential X : ℂ) * MGX048.endpointAverage p t f X)
      2 (Operators.torusLaw p.N p.M) := (MGX048.potential_memLp_top hp).fun_mul hF
  unfold quadraticApprox
  rw [quadraticAverage_split hf ht,
    MGX048.toL2_sub ((hF.sub (h1.const_smul Complex.I)).sub (h2.const_smul (1/2)))
      (hV.const_smul t),
    MGX048.toL2_sub (hF.sub (h1.const_smul Complex.I)) (h2.const_smul (1/2)),
    MGX048.toL2_sub hF (h1.const_smul Complex.I),
    toL2_complex_smul h1, toL2_complex_smul h2, MGX048.toL2_real_smul hV]

theorem hamiltonian_split (p : Problem) (f : State p → ℂ) :
    testHamiltonian p f = MGX048.laplacian p f + Complex.I • magneticDrift p f +
      magneticSquare p f + (fun X => (p.potential X : ℂ)*f X) := by
  funext X
  simp only [testHamiltonian, MGX048.laplacian, magneticDrift, magneticSquare,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_sum,
    Complex.ofReal_pow]
  ring

theorem gaussianTaylorLimit_of_phase_limits (hlinear : LinearPhaseLimitStatement)
    (hsquare : SquarePhaseLimitStatement) : GaussianTaylorLimitStatement := by
  intro p hp f hf
  have h := (((MGX048.endpoint_generator hf).add ((hlinear p hp f hf).const_smul Complex.I)).add
    ((hsquare p hp f hf).const_smul (1/2 : ℂ))).add (MGX048.potential_endpoint_tendsto hp hf)
  have hmem := (MGX048.laplacian_memLp hf).add ((magneticDrift_memLp hf).const_smul Complex.I)
  rw [hamiltonian_split, MGX048.toL2_add (hmem.add (magneticSquare_memLp hf))
      ((MGX048.potential_memLp_top hp).fun_mul (MGX048.test_memLp hf)),
    MGX048.toL2_add hmem (magneticSquare_memLp hf),
    MGX048.toL2_add (MGX048.laplacian_memLp hf) ((magneticDrift_memLp hf).const_smul Complex.I),
    toL2_complex_smul (magneticDrift_memLp hf)]
  have hc : (1/2 : ℂ)*2 = 1 := by norm_num
  simp only [smul_smul, hc, one_smul] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [quadraticApprox_split hp hf ht]
  have he : Operators.scalar (testJet p f) -
      (toL2 (Operators.torusLaw p.N p.M) (MGX048.endpointAverage p t f) -
        Complex.I • toL2 (Operators.torusLaw p.N p.M) (phaseAverage p 1 t f) -
        (1/2 : ℂ) • toL2 (Operators.torusLaw p.N p.M) (phaseAverage p 2 t f) -
        t • toL2 (Operators.torusLaw p.N p.M)
          (fun X => (p.potential X : ℂ)*MGX048.endpointAverage p t f X)) =
      ((Operators.scalar (testJet p f) -
        toL2 (Operators.torusLaw p.N p.M) (MGX048.endpointAverage p t f)) +
        Complex.I • toL2 (Operators.torusLaw p.N p.M) (phaseAverage p 1 t f)) +
        (1/2 : ℂ) • toL2 (Operators.torusLaw p.N p.M) (phaseAverage p 2 t f) +
        t • toL2 (Operators.torusLaw p.N p.M)
          (fun X => (p.potential X : ℂ)*MGX048.endpointAverage p t f X) := by abel
  have htne : t ≠ 0 := ne_of_gt ht
  rw [he]
  simp only [smul_add, smul_comm (t⁻¹ : ℝ) Complex.I, smul_comm (t⁻¹ : ℝ) (1/2 : ℂ),
    smul_smul, inv_mul_cancel₀ htne, one_smul]

end SFLean.Full.Contrib.CC01.Rot
