module

public import SFLean.W.MGX048.FreeGenerator

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX048
open SFLean.Full.Defs SFLean.Full.Magnetic

theorem potential_memLp_top {p : Problem} (hp : Regular p) :
    MemLp (fun X => (p.potential X : ℂ)) ∞ (Operators.torusLaw p.N p.M) := by
  apply memLp_top_of_bound
    (Complex.measurable_ofReal.comp hp.2.measurable).aestronglyMeasurable p.bound
  exact Eventually.of_forall fun X => by
    simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using
      hp.1.2.2.2.2.2.1 X

theorem multiplier_toL2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {v f : α → ℂ} (hv : MemLp v ∞ μ) (hf : MemLp f 2 μ) :
    OAI.L2Multiplier.clm v hv (toL2 μ f) = toL2 μ (fun x => v x * f x) := by
  have hvf : MemLp (fun x => v x * f x) 2 μ := hv.fun_mul hf
  rw [toL2_eq_toLp hf, toL2_eq_toLp hvf]
  apply Lp.ext
  filter_upwards [OAI.L2Multiplier.coe_clm v hv (hf.toLp f), hf.coeFn_toLp,
    hvf.coeFn_toLp] with x hmul hfx hvfx
  rw [hmul, hfx, hvfx]

theorem toL2_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    toL2 μ (f - g) = toL2 μ f - toL2 μ g := by
  rw [sub_eq_add_neg, toL2_add hf hg.neg, toL2_neg hg, sub_eq_add_neg]

theorem toL2_real_smul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) (r : ℝ) :
    toL2 μ (r • f) = r • toL2 μ f := by
  rw [toL2_eq_toLp (hf.const_smul r), toL2_eq_toLp hf, MemLp.toLp_const_smul]

theorem potential_endpoint_tendsto {p : Problem} {f : State p → ℂ}
    (hp : Regular p) (hf : Test p f) :
    Tendsto (fun t : ℝ => toL2 (Operators.torusLaw p.N p.M)
      (fun X => (p.potential X : ℂ) * endpointAverage p t f X)) (𝓝[>] 0)
      (𝓝 (toL2 (Operators.torusLaw p.N p.M) (fun X => (p.potential X : ℂ) * f X))) := by
  have h := (OAI.L2Multiplier.clm _ (potential_memLp_top hp)).continuous.tendsto
    (toL2 (Operators.torusLaw p.N p.M) f)
  simpa only [Function.comp_def, multiplier_toL2 (potential_memLp_top hp) (test_memLp hf),
    multiplier_toL2 (potential_memLp_top hp) (endpointAverage_memLp hf _)] using
      h.comp (endpoint_tendsto hf)

theorem quadraticAverage_zero_field (p : Problem) (hfield : p.field = 0)
    (t : ℝ) (f : State p → ℂ) :
    quadraticAverage p t f = endpointAverage p t f -
      t • (fun X => (p.potential X : ℂ) * endpointAverage p t f X) := by
  funext X
  simp only [quadraticAverage, freePhase, hfield, inner_zero_left, Complex.ofReal_zero,
    mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), zero_div]
  rw [integral_const_mul]
  simp only [Pi.sub_apply, Pi.smul_apply, RCLike.real_smul_eq_coe_mul, endpointAverage,
    Complex.ofReal_mul, RCLike.ofReal_eq_complex_ofReal]
  ring

theorem quadraticAverage_memLp_zero_field {p : Problem} {f : State p → ℂ}
    (hp : Regular p) (hf : Test p f) (hfield : p.field = 0) (t : ℝ) :
    MemLp (quadraticAverage p t f) 2 (Operators.torusLaw p.N p.M) := by
  rw [quadraticAverage_zero_field p hfield t f]
  exact (endpointAverage_memLp hf t).sub
    (((potential_memLp_top hp).fun_mul (endpointAverage_memLp hf t)).const_smul t)

theorem quadraticApprox_zero_field {p : Problem} {f : State p → ℂ}
    (hp : Regular p) (hf : Test p f) (hfield : p.field = 0) (t : ℝ) :
    quadraticApprox p t f =
      toL2 (Operators.torusLaw p.N p.M) (endpointAverage p t f) -
        t • toL2 (Operators.torusLaw p.N p.M)
          (fun X => (p.potential X : ℂ) * endpointAverage p t f X) := by
  unfold quadraticApprox
  rw [quadraticAverage_zero_field p hfield t f,
    toL2_sub (endpointAverage_memLp hf t)
      (((potential_memLp_top hp).fun_mul (endpointAverage_memLp hf t)).const_smul t),
    toL2_real_smul ((potential_memLp_top hp).fun_mul (endpointAverage_memLp hf t))]

theorem testHamiltonian_zero_field (p : Problem) (hfield : p.field = 0)
    (f : State p → ℂ) :
    testHamiltonian p f = laplacian p f + (fun X => (p.potential X : ℂ) * f X) := by
  have hC (X : State p) (d : Paths.Direction p.N) : coefficient p X d = 0 := by
    rcases d with ⟨i, c⟩
    fin_cases c <;> simp [coefficient, hfield, Paths.cross3, crossProduct]
  funext X
  simp [testHamiltonian, laplacian, hC]

theorem gaussianTaylor_zero_field {p : Problem} {f : State p → ℂ}
    (hp : Regular p) (hf : Test p f) (hfield : p.field = 0) :
    MemLp f 2 (Operators.torusLaw p.N p.M) ∧
    MemLp (testHamiltonian p f) 2 (Operators.torusLaw p.N p.M) ∧
    Tendsto (fun t : ℝ => t⁻¹ • (Operators.scalar (testJet p f) - quadraticApprox p t f))
      (𝓝[>] 0) (𝓝 (toL2 (Operators.torusLaw p.N p.M) (testHamiltonian p f))) := by
  refine ⟨test_memLp hf, testHamiltonian_memLp hp hf, ?_⟩
  have h := (endpoint_generator hf).add (potential_endpoint_tendsto hp hf)
  rw [testHamiltonian_zero_field p hfield f,
    toL2_add (laplacian_memLp hf) ((potential_memLp_top hp).fun_mul (test_memLp hf))]
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [quadraticApprox_zero_field hp hf hfield t]
  have he : Operators.scalar (testJet p f) -
      (toL2 (Operators.torusLaw p.N p.M) (endpointAverage p t f) -
        t • toL2 (Operators.torusLaw p.N p.M)
          (fun X => (p.potential X : ℂ) * endpointAverage p t f X)) =
      (Operators.scalar (testJet p f) -
        toL2 (Operators.torusLaw p.N p.M) (endpointAverage p t f)) +
          t • toL2 (Operators.torusLaw p.N p.M)
            (fun X => (p.potential X : ℂ) * endpointAverage p t f X) := by abel
  rw [he, smul_add, smul_smul, inv_mul_cancel₀ (ne_of_gt ht), one_smul]

end SFLean.Full.W.MGX048
