module

public import SFLean.W.CC01.Source.Matching
public import SFLean.Full.Contrib.CC01.NCRI.LocalClosure
public import SFLean.Full.Contrib.CC01.Source.Residual

@[expose] public section

noncomputable section
set_option maxHeartbeats 800000
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal Classical

namespace SFLean.Full.W.CC01.Source
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

def retainedEvent (p : Parameters) (i : Row p) : Set (Marked p) :=
  {z | i ∈ rows p (expose p z)}

theorem measurableSet_retainedEvent (p : Parameters) (i : Row p) :
    MeasurableSet (retainedEvent p i) := by
  have h := (SFLean.Full.W.LNX045.measurableSet_row_mem p i).preimage
    (SFLean.Full.W.LNX045.measurable_expose p)
  exact h

theorem ae_matchingRaw_retained (p : Parameters) (E : Exposed p) (i : Row p) :
    ∀ᵐ z ∂matchingRaw p E, (z ∈ retainedEvent p i ↔ i ∈ rows p E) := by
  have hm : MeasurableSet {z : Marked p | z ∈ retainedEvent p i ↔ i ∈ rows p E} := by
    by_cases hi : i ∈ rows p E
    · simpa only [hi, iff_true, ofPred_mem_eq] using measurableSet_retainedEvent p i
    · simpa only [hi, iff_false, Set.compl_def] using
        (measurableSet_retainedEvent p i).compl
  rw [matchingRaw, Measure.ae_sum_iff]
  intro π
  unfold matchingMeasure
  split_ifs
  · have hrec : Measurable (reconstruct p E π) :=
      (SFLean.Full.W.LNX038.measurable_reconstruct p π).comp
        (measurable_const.prodMk measurable_id)
    apply (ae_map_iff hrec.aemeasurable hm).mpr
    exact ae_of_all _ fun _ => Iff.rfl
  · simp only [ae_zero, Filter.eventually_bot]

theorem lintegral_matchingRaw_source_restrict (p : Parameters) (E : Exposed p)
    (hE : attained p E) (i : Row p)
    (f : SourceKey p × Path → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, (retainedEvent p i).indicator
      (fun z => f (sourceKey p i z, pathOf p z.1 i)) z ∂matchingRaw p E) =
    ∫⁻ z, (retainedEvent p i).indicator
      (fun z => ∫⁻ w, f (sourceKey p i z, w)
        ∂sourceRowKernel p i (sourceKey p i z)) z ∂matchingRaw p E := by
  by_cases hi : i ∈ rows p E
  · calc
      _ = ∫⁻ z, f (sourceKey p i z, pathOf p z.1 i) ∂matchingRaw p E := by
        apply lintegral_congr_ae
        filter_upwards [ae_matchingRaw_retained p E i] with z hz
        exact indicator_of_mem (hz.mpr hi) _
      _ = ∫⁻ z, ∫⁻ w, f (sourceKey p i z, w)
          ∂sourceRowKernel p i (sourceKey p i z) ∂matchingRaw p E :=
        lintegral_matchingRaw_source p E hE i hi f hf
      _ = _ := by
        apply lintegral_congr_ae
        filter_upwards [ae_matchingRaw_retained p E i] with z hz
        simp only [indicator_of_mem (hz.mpr hi)]
  · have hz (g : Marked p → ℝ≥0∞) :
        (∫⁻ z, (retainedEvent p i).indicator g z ∂matchingRaw p E) = 0 := by
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [ae_matchingRaw_retained p E i] with z hz
      exact indicator_of_notMem (fun h => hi (hz.mp h)) _
    rw [hz, hz]

theorem lintegral_conditionalLaw_source_restrict (p : Parameters) (E : Exposed p)
    (hE : attained p E) (i : Row p)
    (f : SourceKey p × Path → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, (retainedEvent p i).indicator
      (fun z => f (sourceKey p i z, pathOf p z.1 i)) z ∂conditionalLaw p E) =
    ∫⁻ z, (retainedEvent p i).indicator
      (fun z => ∫⁻ w, f (sourceKey p i z, w)
        ∂sourceRowKernel p i (sourceKey p i z)) z ∂conditionalLaw p E := by
  letI := SFLean.Full.W.LNX045.sourceRowKernel_markov p i
  have hF : Measurable ((retainedEvent p i).indicator
      (fun z => f (sourceKey p i z, pathOf p z.1 i))) :=
    (hf.comp ((SFLean.Full.W.LNX045.measurable_sourceKey p i).prodMk
      ((SFLean.Full.W.LNX045.measurable_pathOf p i).comp measurable_fst))).indicator
        (measurableSet_retainedEvent p i)
  have hG : Measurable ((retainedEvent p i).indicator
      (fun z => ∫⁻ w, f (sourceKey p i z, w)
        ∂sourceRowKernel p i (sourceKey p i z))) :=
    (hf.lintegral_kernel_prod_right'.comp
      (SFLean.Full.W.LNX045.measurable_sourceKey p i)).indicator
        (measurableSet_retainedEvent p i)
  unfold conditionalLaw
  split_ifs
  · simp only [SFLean.Full.NCRI.normalize, lintegral_smul_measure, smul_eq_mul]
    congr 1
    exact lintegral_matchingRaw_source_restrict p E hE i f hf
  · rw [lintegral_dirac' _ hF, lintegral_dirac' _ hG]
    have hn : defaultMarked p ∉ retainedEvent p i := by
      simp [retainedEvent, defaultMarked, rows, expose, retained]
    simp only [indicator_of_notMem hn]

theorem sourceRowIdentity_of_markedMatchingMixture
    (h : SFLean.Full.Contrib.CC01.Source.MarkedMatchingMixtureStatement) :
    SFLean.Full.Contrib.CC01.NCRI.SourceRowIdentityStatement := by
  intro p hp hcfg i
  letI := SFLean.Full.W.LNX034.markedSlab_probability p hp hcfg
  letI := SFLean.Full.W.LNX045.sourceRowKernel_markov p i
  obtain ⟨hcond, hmarkov⟩ := SFLean.Full.W.LNX042.ConditionalKernelStatement_holds p hp
  letI := hmarkov
  let R := retainedEvent p i
  have hR : MeasurableSet R := measurableSet_retainedEvent p i
  have hkey := SFLean.Full.W.LNX045.measurable_sourceKey p i
  have hpath : Measurable (fun z : Marked p => pathOf p z.1 i) :=
    (SFLean.Full.W.LNX045.measurable_pathOf p i).comp measurable_fst
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (hkey.prodMk hpath), Measure.lintegral_compProd hf,
    lintegral_map hf.lintegral_kernel_prod_right' hkey]
  let F : Marked p → ℝ≥0∞ := R.indicator (fun z => f (sourceKey p i z, pathOf p z.1 i))
  let G : Marked p → ℝ≥0∞ := R.indicator
    (fun z => ∫⁻ w, f (sourceKey p i z, w) ∂sourceRowKernel p i (sourceKey p i z))
  have hF : Measurable F := (hf.comp (hkey.prodMk hpath)).indicator hR
  have hG : Measurable G := (hf.lintegral_kernel_prod_right'.comp hkey).indicator hR
  have heq : ∀ᵐ E ∂exposedLaw p,
      (∫⁻ z, F z ∂conditionalKernel p E) = ∫⁻ z, G z ∂conditionalKernel p E := by
    apply (ae_map_iff (SFLean.Full.W.LNX045.measurable_expose p).aemeasurable
      (measurableSet_eq_fun ((Measure.measurable_lintegral hF).comp
        (conditionalKernel p).measurable) ((Measure.measurable_lintegral hG).comp
          (conditionalKernel p).measurable))).mpr
    filter_upwards [SFLean.Full.W.LNX034.markedSlab_selected p hp.1.1] with z hz
    simp only [Function.comp_apply, hcond]
    exact lintegral_conditionalLaw_source_restrict p (expose p z) ⟨z, hz, rfl⟩ i f hf
  change (∫⁻ z, f (sourceKey p i z, pathOf p z.1 i) ∂(markedSlab p).restrict R) =
    ∫⁻ z, (∫⁻ w, f (sourceKey p i z, w) ∂sourceRowKernel p i (sourceKey p i z))
      ∂(markedSlab p).restrict R
  rw [← lintegral_indicator hR, ← lintegral_indicator hR]
  change (∫⁻ z, F z ∂markedSlab p) = ∫⁻ z, G z ∂markedSlab p
  rw [h p hp hcfg,
    Measure.lintegral_bind (conditionalKernel p).measurable.aemeasurable hF.aemeasurable,
    Measure.lintegral_bind (conditionalKernel p).measurable.aemeasurable hG.aemeasurable]
  exact lintegral_congr_ae heq

theorem sourceRowIdentity_of_disintegration (h : DisintegrationStatement) :
    SFLean.Full.Contrib.CC01.NCRI.SourceRowIdentityStatement :=
  sourceRowIdentity_of_markedMatchingMixture (fun p hp hcfg => (h p hp hcfg).1)

theorem sourceRowIdentity_of_referenceFactorization (h : ReferenceFactorizationStatement) :
    SFLean.Full.Contrib.CC01.NCRI.SourceRowIdentityStatement := by
  apply sourceRowIdentity_of_disintegration
  exact SFLean.Full.W.LNX041.disintegration_of_local_nodes h
    (SFLean.Full.W.LNX040.normalizerPositive_of_factorization h
      SFLean.Full.W.LNX039.MatchingBorelStatement_holds
      SFLean.Full.W.LNX035.AllocationBorelStatement_holds)
    SFLean.Full.W.LNX042.ConditionalKernelStatement_holds
    SFLean.Full.W.LNX035.AllocationBorelStatement_holds
    SFLean.Full.W.LNX039.MatchingBorelStatement_holds

theorem sourceRowDisintegration_of_referenceFactorization
    (h : ReferenceFactorizationStatement) : SourceRowDisintegrationStatement :=
  SFLean.Full.Contrib.CC01.NCRI.source_row_disintegration
    (sourceRowIdentity_of_referenceFactorization h)

end SFLean.Full.W.CC01.Source
