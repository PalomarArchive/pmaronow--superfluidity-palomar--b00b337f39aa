module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped ContDiff Topology

namespace SFLean.Full.W.LNX024

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem smooth_square_integrable (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {g : E → ℝ} (hd : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Integrable (fun x => g x ^ 2) μ := by
  have hcont : Continuous (fun x => g x ^ 2) := hd.continuous.pow 2
  have hs : HasCompactSupport (fun x => g x ^ 2) :=
    hc.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  exact hcont.integrable_of_hasCompactSupport hs

omit [FiniteDimensional ℝ E] in
theorem smooth_gradient_square_integrable (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {g : E → ℝ} (hd : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Integrable (fun x => ‖fderiv ℝ g x‖ ^ 2) μ := by
  have hdc : Continuous (fderiv ℝ g) := hd.continuous_fderiv (by simp)
  have hds : HasCompactSupport (fderiv ℝ g) := hc.fderiv ℝ
  have hcont : Continuous (fun x => ‖fderiv ℝ g x‖ ^ 2) := hdc.norm.pow 2
  have hs : HasCompactSupport (fun x => ‖fderiv ℝ g x‖ ^ 2) :=
    hds.comp_left (g := fun t : E →L[ℝ] ℝ => ‖t‖ ^ 2) (by simp)
  exact hcont.integrable_of_hasCompactSupport hs

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem square_mass_ge (μ : Measure E) {g : E → ℝ} {K : Set E}
    (hK : MeasurableSet K) (hKf : μ K ≠ ⊤) (hi : Integrable (fun x => g x ^ 2) μ)
    (hg : ∀ x ∈ K, g x = 1) : (μ K).toReal ≤ ∫ x, g x ^ 2 ∂μ := by
  have hconst : IntegrableOn (fun _ : E => (1 : ℝ)) K μ := integrableOn_const hKf
  calc
    (μ K).toReal = ∫ _ in K, (1 : ℝ) ∂μ := by simp [Measure.real]
    _ ≤ ∫ x in K, g x ^ 2 ∂μ := by
      apply integral_mono_ae (μ := μ.restrict K) hconst hi.integrableOn
      apply ae_restrict_of_forall_mem hK
      intro x hx
      change 1 ≤ g x ^ 2
      rw [hg x hx]
      norm_num
    _ ≤ ∫ x, g x ^ 2 ∂μ := setIntegral_le_integral hi (ae_of_all _ fun x => sq_nonneg _)

theorem smooth_cutoff_on_compact (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {K Ω : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ω ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ Integrable (fun x => g x ^ 2) μ ∧
      Integrable (fun x => ‖fderiv ℝ g x‖ ^ 2) μ ∧ (μ K).toReal ≤ ∫ x, g x ^ 2 ∂μ := by
  obtain ⟨V, hVo, hKV, hVΩ⟩ :=
    hK.exists_isOpen_closure_subset (hΩo.mem_nhdsSet.mpr hKΩ)
  obtain ⟨g, hgd, hgr, hgs, hgK⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hVo hK.isClosed hKV
  have hgc : HasCompactSupport g := by
    change IsCompact (closure (Function.support g))
    rw [hgs]
    exact Metric.isCompact_of_isClosed_isBounded isClosed_closure (hΩb.subset hVΩ)
  have hgi := smooth_square_integrable μ hgd hgc
  refine ⟨g, hgd, hgc, ?_, ?_, hgi, smooth_gradient_square_integrable μ hgd hgc, ?_⟩
  · simpa only [tsupport, hgs] using hVΩ
  · intro x
    exact hgr (mem_range_self x)
  · exact square_mass_ge μ hK.measurableSet hK.measure_ne_top hgi
      (fun x hx => (hgK x).mp hx)

theorem smooth_cutoff_mass (μ : Measure E) [Measure.IsAddHaarMeasure μ] {Ω : Set E}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩn : Ω.Nonempty) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ω ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ Integrable (fun x => g x ^ 2) μ ∧
      Integrable (fun x => ‖fderiv ℝ g x‖ ^ 2) μ ∧
      0 < (∫ x, g x ^ 2 ∂μ) ∧ (μ Ω).toReal / 2 ≤ ∫ x, g x ^ 2 ∂μ := by
  have hf : μ Ω ≠ ⊤ := hΩb.measure_lt_top.ne
  have hp : 0 < (μ Ω).toReal :=
    ENNReal.toReal_pos (hΩo.measure_pos μ hΩn).ne' hf
  have hhalf : ENNReal.ofReal ((μ Ω).toReal / 2) < μ Ω :=
    (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hf).2 (by linarith)
  obtain ⟨K, hKΩ, hK, hKm⟩ :=
    hΩo.measurableSet.exists_lt_isCompact_of_ne_top hf hhalf
  have hKf : μ K ≠ ⊤ := ne_top_of_le_ne_top hf (measure_mono hKΩ)
  have hKr : (μ Ω).toReal / 2 < (μ K).toReal :=
    (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hKf).1 hKm
  obtain ⟨g, hd, hc, hs, hb, hi, he, hm⟩ := smooth_cutoff_on_compact μ hK hKΩ hΩo hΩb
  refine ⟨g, hd, hc, hs, hb, hi, he, ?_, hKr.le.trans hm⟩
  linarith

end SFLean.Full.W.LNX024
