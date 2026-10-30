module

public import SFLean.Full.Surgery.GlobalNodes
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace SFLean.Full.W.SGW012
open SFLean.SkeletonB SFLean.Full.Surgery

theorem lintegral_fullLaw (S : SurgeryModel) (hm : S.MatchingLaws)
    (hσ : IsProbabilityMeasure S.skelLaw)
    (f : S.X × (S.Skel × S.Skel) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f (z.2,z.1.2) ∂fullLaw S) =
      ∫⁻ z, f z ∂(S.μ.prod (S.skelLaw.prod S.skelLaw)) := by
  letI : IsProbabilityMeasure S.ν := hm.2.2.2.2.2.1
  letI : IsProbabilityMeasure S.μ := hm.2.2.2.2.2.2.1
  letI : IsProbabilityMeasure S.skelLaw := hσ
  letI : IsMarkovKernel S.cond := hm.2.2.2.2.2.2.2.2.2.1
  have hdis : S.cond ∘ₘ S.ν = S.μ := by
    have hh := hm.2.2.2.2.2.2.2.2.2.2.1.2
    rwa [hm.2.2.2.2.2.2.2.2.1] at hh
  have hf' : Measurable (fun z : (S.Exp × (S.Skel × S.Skel)) × S.X =>
      f (z.2,z.1.2)) :=
    hf.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hg : Measurable (fun z : S.Exp × (S.Skel × S.Skel) =>
      ∫⁻ x, f (x,z.2) ∂S.cond z.1) := by
    exact hf'.lintegral_kernel_prod_right' (κ := S.cond.comap Prod.fst measurable_fst)
  rw [fullLaw, Measure.lintegral_compProd hf']
  simp only [Kernel.comap_apply]
  rw [lintegral_prod _ hg.aemeasurable]
  rw [lintegral_lintegral_swap hg.aemeasurable]
  rw [lintegral_prod_symm _ hf.aemeasurable]
  apply lintegral_congr
  intro s
  have hs : Measurable (fun x => f (x,s)) := hf.comp measurable_prodMk_right
  rw [← hdis, Measure.comp_eq_comp_const_apply,
    Kernel.lintegral_comp _ _ _ hs]
  rfl

theorem nonnegative_envelope_disintegration (S : SurgeryModel) (hm : S.MatchingLaws)
    (hσ : IsProbabilityMeasure S.skelLaw)
    (f : S.X × (S.Skel × S.Skel) → ℝ) (hf : Measurable f)
    (hf0 : ∀ z, 0 ≤ f z)
    (hfi : Integrable f (S.μ.prod (S.skelLaw.prod S.skelLaw))) :
    Integrable (fun z : S.Exp × (S.Skel × S.Skel) =>
      ∫ x, f (x,z.2) ∂S.cond z.1) (S.ν.prod (S.skelLaw.prod S.skelLaw)) ∧
    (∫ z, ∫ x, f (x,z.2) ∂S.cond z.1
      ∂(S.ν.prod (S.skelLaw.prod S.skelLaw))) =
      ∫ z, f z ∂(S.μ.prod (S.skelLaw.prod S.skelLaw)) := by
  letI : IsProbabilityMeasure S.ν := hm.2.2.2.2.2.1
  letI : IsProbabilityMeasure S.μ := hm.2.2.2.2.2.2.1
  letI : IsProbabilityMeasure S.skelLaw := hσ
  letI : IsMarkovKernel S.cond := hm.2.2.2.2.2.2.2.2.2.1
  have hf' : Measurable (fun z : (S.Exp × (S.Skel × S.Skel)) × S.X =>
      f (z.2,z.1.2)) :=
    hf.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hfull : Integrable (fun z => f (z.2,z.1.2)) (fullLaw S) := by
    apply (lintegral_ofReal_ne_top_iff_integrable hf'.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => hf0 _)).1
    rw [lintegral_fullLaw S hm hσ _ hf.ennreal_ofReal]
    exact (lintegral_ofReal_ne_top_iff_integrable hfi.aestronglyMeasurable
      (Filter.Eventually.of_forall hf0)).2 hfi
  have hout := ((Measure.integrable_compProd_iff hfull.aestronglyMeasurable).1 hfull).2
  have hnorm : ∀ z, ‖f z‖ = f z := fun z => Real.norm_of_nonneg (hf0 z)
  simp only [hnorm, Kernel.comap_apply] at hout
  refine ⟨hout, ?_⟩
  calc
    _ = ∫ z, f (z.2,z.1.2) ∂fullLaw S := (Measure.integral_compProd hfull).symm
    _ = (∫⁻ z, ENNReal.ofReal (f (z.2,z.1.2)) ∂fullLaw S).toReal :=
      integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun z => hf0 _) hf'.aestronglyMeasurable
    _ = (∫⁻ z, ENNReal.ofReal (f z)
        ∂(S.μ.prod (S.skelLaw.prod S.skelLaw))).toReal := by
      rw [lintegral_fullLaw S hm hσ _ hf.ennreal_ofReal]
    _ = _ := (integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall hf0) hfi.aestronglyMeasurable).symm

theorem integral_le_nonnegative_majorant {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f g : Ω → ℝ) (hg : Integrable g μ)
    (hg0 : ∀ z, 0 ≤ g z) (hfg : f ≤ᵐ[μ] g) :
    (∫ z, f z ∂μ) ≤ ∫ z, g z ∂μ := by
  by_cases hf : Integrable f μ
  · exact integral_mono_ae hf hg hfg
  · rw [integral_undef hf]
    exact integral_nonneg hg0

end SFLean.Full.W.SGW012
