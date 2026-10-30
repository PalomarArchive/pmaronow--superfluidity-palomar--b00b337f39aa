module

public import SFLean.W.THX006.Covariance
public import SFLean.W.THW008.PureSlice
public import SFLean.W.THW025.KineticSymmetry
public import SFLean.W.THW019.FormLinearity
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

noncomputable section

open Classical MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal

namespace SFLean.Full.W.THX006

open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW008

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]

theorem stronglyMeasurable_countable_family {v : ℕ → Ω → E}
    (hv : ∀ n, StronglyMeasurable (v n)) :
    StronglyMeasurable (fun z : ℕ × Ω => v z.1 z.2) :=
  stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (fun _ => continuous_of_discreteTopology) hv

theorem integrable_count_prod {μ : Measure Ω} [SFinite μ] {v : ℕ → Ω → E}
    (hv : ∀ n, StronglyMeasurable (v n)) (hi : ∀ n, Integrable (v n) μ)
    (hs : Summable (fun n => ∫ x, ‖v n x‖ ∂μ)) :
    Integrable (fun z : ℕ × Ω => v z.1 z.2) (Measure.count.prod μ) := by
  apply (integrable_prod_iff (stronglyMeasurable_countable_family hv).aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall hi, integrable_count_iff.mpr ?_⟩
  simpa only [Real.norm_of_nonneg (integral_nonneg (fun x => norm_nonneg _))] using hs

theorem integral_count_prod [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [SFinite μ]
    {v : ℕ × Ω → E} (hi : Integrable v (Measure.count.prod μ)) :
    (∫ z, v z ∂Measure.count.prod μ) = ∑' n, ∫ x, v (n,x) ∂μ := by
  rw [integral_prod _ hi, integral_countable hi.integral_prod_left]
  simp

def sliceEnsemble (g : Geometry) (i k : ℕ) (σ : State g (i+k))
    (z : ℕ × Config k) : Jet g i :=
  (Real.sqrt (σ.weight z.1) : ℂ) • SFLean.Full.W.THW008.jetSlice g i k (σ.vector z.1) z.2

theorem jetSlice_stronglyMeasurable (g : Geometry) (i k : ℕ) (u : Jet g (i+k)) :
    StronglyMeasurable (SFLean.Full.W.THW008.jetSlice g i k u) := by
  letI := SFLean.Full.W.THW008.configLaw_sigmaFinite g i
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have : SecondCountableTopology ↥(Scalar g i) := inferInstance
  borelize ↥(Scalar g i)
  change StronglyMeasurable (fun Y =>
    (SFLean.Full.W.THW008.scalarSlice g i k u.1 Y,
      fun p : Direction i => SFLean.Full.W.THW008.scalarSlice g i k
        (u.2 (Fin.castAdd k p.1,p.2)) Y))
  apply (SFLean.Full.W.THW008.scalarSlice_stronglyMeasurable g i k u.1).prodMk
  apply Measurable.stronglyMeasurable
  exact measurable_pi_iff.mpr (fun p : Direction i =>
    (SFLean.Full.W.THW008.scalarSlice_stronglyMeasurable g i k
      (u.2 (Fin.castAdd k p.1,p.2))).measurable)

theorem sliceEnsemble_stronglyMeasurable (g : Geometry) (i k : ℕ) (σ : State g (i+k)) :
    StronglyMeasurable (sliceEnsemble g i k σ) := by
  unfold sliceEnsemble
  exact stronglyMeasurable_countable_family (fun n =>
    (jetSlice_stronglyMeasurable g i k (σ.vector n)).const_smul
      (Real.sqrt (σ.weight n) : ℂ))

theorem sliceEnsemble_scalar_norm_sq (g : Geometry) (i k : ℕ) (σ : State g (i+k))
    (hw : ∀ n, 0 ≤ σ.weight n) (n : ℕ) (Y : Config k) :
    ‖(sliceEnsemble g i k σ (n,Y)).1‖ ^ 2 =
      σ.weight n * ‖SFLean.Full.W.THW008.scalarSlice g i k (σ.vector n).1 Y‖ ^ 2 := by
  change ‖(Real.sqrt (σ.weight n) : ℂ) •
    SFLean.Full.W.THW008.scalarSlice g i k (σ.vector n).1 Y‖ ^ 2 = _
  rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hw n)]

theorem stateValid_spectral {g : Geometry} {j : ℕ} {r : ℝ}
    {σ : State g j} (hσ : stateValid r univ σ) : spectralStateValid σ :=
  ⟨hσ.1, hσ.2.1, fun n hn => (hσ.2.2.1 n hn).2, hσ.2.2.2⟩

theorem sliceEnsemble_scalar_integrable {g : Geometry} {i k : ℕ} {r : ℝ}
    {σ : State g (i+k)} (hσ : stateValid r univ σ) :
    Integrable (fun z => ‖(sliceEnsemble g i k σ z).1‖ ^ 2)
      (Measure.count.prod (configLaw g k)) := by
  letI := configLaw_sigmaFinite g k
  have heq : (fun z => ‖(sliceEnsemble g i k σ z).1‖ ^ 2) =
      fun z : ℕ × Config k => σ.weight z.1 *
        ‖scalarSlice g i k (σ.vector z.1).1 z.2‖ ^ 2 := by
    funext z
    exact sliceEnsemble_scalar_norm_sq g i k σ hσ.1 z.1 z.2
  rw [heq]
  apply integrable_count_prod (v := fun n Y =>
    σ.weight n * ‖scalarSlice g i k (σ.vector n).1 Y‖ ^ 2)
  · intro n
    exact (((scalarSlice_stronglyMeasurable g i k (σ.vector n).1).norm).pow 2).const_mul _
  · intro n
    exact (scalarSlice_integrable_norm_sq g i k (σ.vector n).1).const_mul _
  · simpa only [Real.norm_of_nonneg (mul_nonneg (hσ.1 _) (sq_nonneg _)),
      integral_const_mul, scalarSlice_integral_norm_sq,
      SFLean.Full.W.THW025.weight_mul_norm_sq (stateValid_spectral hσ)] using hσ.2.1.summable

theorem sliceEnsemble_scalar_integral {g : Geometry} {i k : ℕ} {r : ℝ}
    {σ : State g (i+k)} (hσ : stateValid r univ σ) :
    (∫ z, ‖(sliceEnsemble g i k σ z).1‖ ^ 2
      ∂Measure.count.prod (configLaw g k)) = 1 := by
  letI := configLaw_sigmaFinite g k
  rw [integral_count_prod (sliceEnsemble_scalar_integrable hσ)]
  simp_rw [sliceEnsemble_scalar_norm_sq g i k σ hσ.1,
    integral_const_mul, scalarSlice_integral_norm_sq,
    SFLean.Full.W.THW025.weight_mul_norm_sq (stateValid_spectral hσ)]
  exact hσ.2.1.tsum_eq

theorem kinetic_smul {g : Geometry} {i : ℕ} (a : ℂ) (u : Jet g i) :
    kinetic (a • u) = ‖a‖ ^ 2 * kinetic u := by
  simp [kinetic, norm_smul, mul_pow, Finset.mul_sum]

theorem sliceEnsemble_kinetic (g : Geometry) (i k : ℕ) (σ : State g (i+k))
    (hw : ∀ n, 0 ≤ σ.weight n) (n : ℕ) (Y : Config k) :
    kinetic (sliceEnsemble g i k σ (n,Y)) =
      σ.weight n * kinetic (jetSlice g i k (σ.vector n) Y) := by
  rw [sliceEnsemble, kinetic_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hw n)]

theorem sliceEnsemble_kinetic_integrable {g : Geometry} {i k : ℕ} {r : ℝ}
    {σ : State g (i+k)} (hσ : stateValid r univ σ) (hkin : finiteKinetic σ) :
    Integrable (fun z => kinetic (sliceEnsemble g i k σ z))
      (Measure.count.prod (configLaw g k)) := by
  letI := configLaw_sigmaFinite g k
  have hc : Continuous (kinetic (g := g) (j := i)) := by
    unfold kinetic
    fun_prop
  have heq : (fun z => kinetic (sliceEnsemble g i k σ z)) =
      fun z : ℕ × Config k => σ.weight z.1 * kinetic (jetSlice g i k (σ.vector z.1) z.2) := by
    funext z
    exact sliceEnsemble_kinetic g i k σ hσ.1 z.1 z.2
  rw [heq]
  apply integrable_count_prod (v := fun n Y =>
    σ.weight n * kinetic (jetSlice g i k (σ.vector n) Y))
  · intro n
    exact (hc.comp_stronglyMeasurable (jetSlice_stronglyMeasurable g i k (σ.vector n))).const_mul _
  · intro n
    exact (jetSlice_integrable_kinetic g i k (σ.vector n)).const_mul _
  · simpa only [Real.norm_of_nonneg (mul_nonneg (hσ.1 _) (kinetic_nonneg _)),
      integral_const_mul, jetSlice_integral_kinetic, ← selectedKinetic_append] using
      SFLean.Full.W.THW025.state_selectedKinetic_summable hσ.1 hkin
        (Finset.univ.filter (fun q : Fin (i+k) => q.val < i))

theorem sliceEnsemble_kinetic_integral {g : Geometry} {i k : ℕ} {r : ℝ}
    {σ : State g (i+k)} (hσ : stateValid r univ σ) (hkin : finiteKinetic σ) :
    (i+k : ℝ) * (∫ z, kinetic (sliceEnsemble g i k σ z)
      ∂Measure.count.prod (configLaw g k)) = (i : ℝ) * stateKinetic σ := by
  letI := configLaw_sigmaFinite g k
  rw [integral_count_prod (sliceEnsemble_kinetic_integrable hσ hkin)]
  simp_rw [sliceEnsemble_kinetic g i k σ hσ.1,
    integral_const_mul, jetSlice_integral_kinetic, ← selectedKinetic_append]
  exact_mod_cast SFLean.Full.W.THW025.state_retainedKinetic hσ i (Nat.le_add_right i k)

theorem sliceEnsemble_mem_formDomain {g : Geometry} {i k : ℕ} {r : ℝ}
    {σ : State g (i+k)} (hσ : stateValid r univ σ) :
    ∀ᵐ z ∂Measure.count.prod (configLaw g k),
      sliceEnsemble g i k σ z ∈ formDomain g r i univ true := by
  letI := configLaw_sigmaFinite g k
  borelize (Jet g i)
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr
  · apply Measure.ae_count_iff.mpr
    intro n
    by_cases hn : 0 < σ.weight n
    · filter_upwards [jetSlice_mem_formDomain_ae (hσ.2.2.1 n hn).1] with Y hY
      exact (SFLean.Full.W.THW019.formSubmodule g r i univ true).smul_mem
        (Real.sqrt (σ.weight n) : ℂ) hY
    · have hz : σ.weight n = 0 := le_antisymm (le_of_not_gt hn) (hσ.1 n)
      filter_upwards [] with Y
      simp only [sliceEnsemble, hz, Real.sqrt_zero, Complex.ofReal_zero, zero_smul]
      exact subset_closure (SFLean.Full.W.THW019.smoothCore_zero g r i univ true)
  · exact (formDomain_closed g r i univ true).measurableSet.preimage
      (sliceEnsemble_stronglyMeasurable g i k σ).measurable

theorem retained_scalar_operator {g : Geometry} {i k : ℕ} {r : ℝ}
    {σ : State g (i+k)} (hσ : stateValid r univ σ) :
    ∃ A : OAI.HardSphere.Density.Operator (Scalar g i),
      ∀ u v : Scalar g i, inner ℂ u (A.toCLM v) =
        ∫ z, inner ℂ u (sliceEnsemble g i k σ z).1 *
          inner ℂ (sliceEnsemble g i k σ z).1 v
          ∂Measure.count.prod (configLaw g k) := by
  letI := configLaw_sigmaFinite g i
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have hv : AEStronglyMeasurable (fun z => (sliceEnsemble g i k σ z).1)
      (Measure.count.prod (configLaw g k)) :=
    (continuous_fst.comp_stronglyMeasurable
      (sliceEnsemble_stronglyMeasurable g i k σ)).aestronglyMeasurable
  obtain ⟨A, hA⟩ := covariance_operator hv (sliceEnsemble_scalar_integrable hσ)
    (sliceEnsemble_scalar_integral hσ)
  refine ⟨A, fun u v => ?_⟩
  rw [hA]
  exact covariance_pair hv (sliceEnsemble_scalar_integrable hσ) u v

theorem retained_scalar_state {g : Geometry} {i k : ℕ} {r : ℝ}
    {σ : State g (i+k)} (hσ : stateValid r univ σ) :
    ∃ ρ : State g i, spectralStateValid ρ ∧
      ∀ u v : Scalar g i, statePair ρ u v =
        ∫ z, inner ℂ u (sliceEnsemble g i k σ z).1 *
          inner ℂ (sliceEnsemble g i k σ z).1 v
          ∂Measure.count.prod (configLaw g k) := by
  obtain ⟨A, hA⟩ := retained_scalar_operator hσ
  obtain ⟨ρ, hρ, hpair⟩ := SFLean.Full.W.THW010.DensitySpectralizationStatement_holds g i A
  exact ⟨ρ, hρ, fun u v => (hpair u v).trans (hA u v)⟩

end SFLean.Full.W.THX006
