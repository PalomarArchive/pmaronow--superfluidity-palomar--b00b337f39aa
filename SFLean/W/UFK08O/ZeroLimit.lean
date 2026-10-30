module

public import SFLean.W.UFK08O.Pairing

@[expose] public section

/-! Small-time limit of the survival-weighted sample integral.

As the time tends to zero the lifted bridge path converges, uniformly in its time
parameter, to its starting point.  A start in the open set therefore survives for all small
times, and a start outside the open set does not contribute because the observable vanishes
there.  Dominated convergence on the finite sample law gives the limit. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK08O

open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths SFLean.Full.W.UFK07S

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Operators.Length}

theorem liftPath_zero (κ : ι → ℝ) (X z : ι → ℝ) (b : BridgeFamily ι) :
    liftPath κ 0 X z b = ContinuousMap.const Time X := by
  ext u i
  simp [liftPath]

theorem shiftPoint_zero (κ : ι → ℝ) (X z : ι → ℝ) : shiftPoint κ 0 X z = X := by
  funext i
  simp [shiftPoint]

theorem continuous_liftPath_time (κ : ι → ℝ) (X z : ι → ℝ) (b : BridgeFamily ι) :
    Continuous (fun t : ℝ => liftPath κ t X z b) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ℝ × Time =>
    fun i => X i + Real.sqrt (2 * κ i * p.1) * (p.2.val * z i + b i p.2))
  fun_prop

theorem continuous_shiftPoint_time (κ : ι → ℝ) (X z : ι → ℝ) :
    Continuous (fun t : ℝ => shiftPoint κ t X z) := by
  unfold shiftPoint
  fun_prop

theorem weight_eventually_one (κ : ι → ℝ) (G : Set (Periodic ι L)) (hG : IsOpen G)
    (ω : Sample ι L) (hω : ω.1 ∈ G) : ∀ᶠ t in 𝓝 (0 : ℝ), weight κ G t ω = 1 := by
  have hX : periodicRepresentative ι L ω.1 ∈ coverDomain L G := by
    change periodicProject ι L (periodicRepresentative ι L ω.1) ∈ G
    rw [project_representative]
    exact hω
  have hmem : liftPath κ 0 (periodicRepresentative ι L ω.1) ω.2.1 ω.2.2 ∈
      {p : C(Time, ι → ℝ) | range p ⊆ coverDomain L G} := by
    rw [liftPath_zero]
    rintro _ ⟨u, rfl⟩
    exact hX
  have h := (continuous_liftPath_time κ (periodicRepresentative ι L ω.1) ω.2.1
    ω.2.2).continuousAt.preimage_mem_nhds
      ((ContinuousMap.isOpen_setOfPred_range_subset (X := Time)
        (coverDomain_open hG)).mem_nhds hmem)
  filter_upwards [h] with t ht
  have hs : ∀ u, liftPath κ t (periodicRepresentative ι L ω.1) ω.2.1 ω.2.2 u ∈
      coverDomain L G := fun u => ht (mem_range_self u)
  unfold weight survival
  rw [if_pos hs]

/-- Integrand of the sample representation of a kernel pairing. -/
def sampleIntegrand (κ : ι → ℝ) (G : Set (Periodic ι L)) (f : Periodic ι L → ℂ) (t : ℝ)
    (ω : Sample ι L) : ℂ :=
  ((weight κ G t ω).toReal : ℂ) * (star (f (endpoint κ t ω).1) * f (endpoint κ t ω).2)

theorem measurable_sampleIntegrand (κ : ι → ℝ) (G : Set (Periodic ι L)) (hG : IsOpen G)
    (f : Periodic ι L → ℂ) (hf : Continuous f) (t : ℝ) :
    Measurable (sampleIntegrand κ G f t) := by
  have he := measurable_endpoint (L := L) κ t
  exact (Complex.measurable_ofReal.comp (measurable_weight κ G hG t).ennreal_toReal).mul
    ((hf.star.measurable.comp (measurable_fst.comp he)).mul
      (hf.measurable.comp (measurable_snd.comp he)))

theorem sampleIntegrand_tendsto (κ : ι → ℝ) (G : Set (Periodic ι L)) (hG : IsOpen G)
    (f : Periodic ι L → ℂ) (hf : Continuous f) (hfG : ∀ x, x ∉ G → f x = 0)
    (ω : Sample ι L) :
    Tendsto (fun t : ℝ => sampleIntegrand κ G f t ω) (𝓝 0) (𝓝 (star (f ω.1) * f ω.1)) := by
  by_cases hω : ω.1 ∈ G
  · have hev := weight_eventually_one κ G hG ω hω
    have hc : Continuous (fun t : ℝ =>
        f (periodicProject ι L (shiftPoint κ t (periodicRepresentative ι L ω.1) ω.2.1))) :=
      hf.comp ((by unfold periodicProject; fun_prop : Continuous (periodicProject ι L)).comp
        (continuous_shiftPoint_time κ _ _))
    have hend := hc.tendsto 0
    rw [shiftPoint_zero, project_representative] at hend
    have hlim := (tendsto_const_nhds (x := star (f ω.1))).mul hend
    apply hlim.congr'
    filter_upwards [hev] with t ht
    simp only [sampleIntegrand, endpoint, ht, ENNReal.toReal_one, Complex.ofReal_one, one_mul]
  · have h0 : f ω.1 = 0 := hfG _ hω
    have he : ∀ t : ℝ, sampleIntegrand κ G f t ω = 0 := fun t => by
      simp only [sampleIntegrand, endpoint, h0, star_zero, zero_mul, mul_zero]
    simp only [he, h0, star_zero, zero_mul]
    exact tendsto_const_nhds

theorem sample_tendsto (κ : ι → ℝ) (G : Set (Periodic ι L)) (hG : IsOpen G)
    (f : Periodic ι L → ℂ) (hf : Continuous f) (hfG : ∀ x, x ∉ G → f x = 0) :
    Tendsto (fun t : ℝ => ∫ ω, sampleIntegrand κ G f t ω ∂sampleLaw ι L) (𝓝 0)
      (𝓝 (∫ x, star (f x) * f x ∂periodicLaw ι L)) := by
  letI := HFKA06.periodicLaw_finite ι L
  letI := stdGauss_probability ι
  letI := bridgeFamily_probability ι
  letI := sampleLaw_finite ι L
  let F : C(Periodic ι L, ℂ) := ⟨f, hf⟩
  have hC : ∀ x, ‖f x‖ ≤ ‖F‖ := fun x => F.norm_coe_le_norm x
  have hlim : (∫ x, star (f x) * f x ∂periodicLaw ι L) =
      ∫ ω, star (f ω.1) * f ω.1 ∂sampleLaw ι L := by
    unfold sampleLaw
    rw [integral_fun_fst (fun x => star (f x) * f x)]
    simp
  rw [hlim]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖F‖ * ‖F‖)
  · exact Eventually.of_forall fun t =>
      (measurable_sampleIntegrand κ G hG f hf t).aestronglyMeasurable
  · refine Eventually.of_forall fun t => Eventually.of_forall fun ω => ?_
    simp only [sampleIntegrand, norm_mul, Complex.norm_real, norm_star, Real.norm_eq_abs,
      abs_of_nonneg ENNReal.toReal_nonneg]
    calc (weight κ G t ω).toReal * (‖f (endpoint κ t ω).1‖ * ‖f (endpoint κ t ω).2‖)
        ≤ 1 * (‖F‖ * ‖F‖) := mul_le_mul (weight_toReal_le κ G t ω)
          (mul_le_mul (hC _) (hC _) (norm_nonneg _) (norm_nonneg _))
          (by positivity) zero_le_one
      _ = ‖F‖ * ‖F‖ := one_mul _
  · exact integrable_const _
  · exact Eventually.of_forall fun ω => sampleIntegrand_tendsto κ G hG f hf hfG ω

end SFLean.Full.W.UFK08O
