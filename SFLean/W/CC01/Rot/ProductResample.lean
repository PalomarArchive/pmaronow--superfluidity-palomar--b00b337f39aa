module

public import SFLean.W.CC01.Rot.GaussianStein

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CC01.Rot

/-- Replacing one independent coordinate by an independent copy preserves its joint law. -/
theorem resample_preserving {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (d : ι) :
    MeasurePreserving (fun z : (ι → α) × α => Function.update z.1 d z.2)
      ((Measure.pi (fun _ : ι => μ)).prod μ) (Measure.pi (fun _ : ι => μ)) := by
  classical
  have hm : Measurable (fun z : (ι → α) × α => Function.update z.1 d z.2) := by
    apply Measurable.of_eval
    intro i
    by_cases h : i = d
    · subst i; simpa using (measurable_snd : Measurable (Prod.snd : (ι → α) × α → α))
    · simpa only [Function.update_of_ne h, Function.comp_def] using (measurable_pi_apply i).comp measurable_fst
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  have hpre : (fun z : (ι → α) × α => Function.update z.1 d z.2) ⁻¹' (univ.pi s) =
      (univ.pi (Function.update s d univ)) ×ˢ s d := by
    ext z
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, ?_⟩
      · by_cases hi : i = d
        · subst i; simp
        · simpa only [Function.update_of_ne hi] using h i
      · simpa using h d
    · rintro ⟨h, hd⟩ i
      by_cases hi : i = d
      · subst i; simpa using hd
      · simpa only [Function.update_of_ne hi] using h i
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod, Measure.pi_pi]
  have hfun : (fun i => μ (Function.update s d univ i)) =
      Function.update (fun i => μ (s i)) d 1 := by
    funext i
    by_cases hi : i = d <;> simp [hi]
  rw [hfun, Finset.prod_update_of_mem (Finset.mem_univ d)]
  simp only [one_mul, Finset.sdiff_singleton_eq_erase]
  exact Finset.prod_erase_mul Finset.univ (fun i => μ (s i)) (Finset.mem_univ d)

theorem integral_resample {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (d : ι) {F : (ι → α) → ℂ}
    (hF : Integrable F (Measure.pi (fun _ : ι => μ))) :
    (∫ w, F w ∂Measure.pi (fun _ : ι => μ)) =
      ∫ w, ∫ y, F (Function.update w d y) ∂μ ∂Measure.pi (fun _ : ι => μ) := by
  classical
  have hm := resample_preserving μ d
  have hi : Integrable (fun z : (ι → α) × α => F (Function.update z.1 d z.2))
      ((Measure.pi (fun _ : ι => μ)).prod μ) := hm.integrable_comp_of_integrable hF
  have h := integral_map hm.measurable.aemeasurable (hm.map_eq.symm ▸ hF.aestronglyMeasurable)
  rw [hm.map_eq] at h
  exact h.trans (integral_prod _ hi)

end SFLean.Full.W.CC01.Rot
