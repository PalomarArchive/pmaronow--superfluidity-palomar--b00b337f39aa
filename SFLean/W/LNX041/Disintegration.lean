module

public import SFLean.W.LNX041.Exposure
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Kernel.MeasurableLIntegral

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SFLean.Full.W.LNX041

theorem exposed_density {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    (μ : Measure X) (ν : Measure E) (ex : X → E) (hex : Measurable ex)
    (raw : E → Measure X)
    (hfactor : ∀ f : E × X → ℝ≥0∞, Measurable f →
      (∫⁻ z, f (ex z, z) ∂μ) = ∫⁻ e, ∫⁻ z, f (e, z) ∂raw e ∂ν) :
    μ.map ex = ν.withDensity (fun e => raw e univ) := by
  ext A hA
  rw [Measure.map_apply hex hA, withDensity_apply _ hA]
  have h := hfactor (fun q => A.indicator (fun _ => 1) q.1)
    ((measurable_const.indicator hA).comp measurable_fst)
  rw [lintegral_indicator_const_comp hex hA, one_mul] at h
  simp only [lintegral_const] at h
  rw [← lintegral_indicator hA]
  refine h.trans (lintegral_congr fun e => ?_)
  by_cases he : e ∈ A <;> simp [he]

theorem raw_eq_mass_smul_ae {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    (μ : Measure X) (ν : Measure E) (ex : X → E) (raw : E → Measure X)
    (κ : Kernel E X) (hm : Measurable (fun e => raw e univ))
    (hdensity : μ.map ex = ν.withDensity (fun e => raw e univ))
    (hgood : ∀ᵐ e ∂μ.map ex, 0 < raw e univ ∧ raw e univ < ⊤)
    (hnorm : ∀ e, raw e univ ≠ 0 → raw e univ ≠ ⊤ →
      κ e = (raw e univ)⁻¹ • raw e) :
    ∀ᵐ e ∂ν, raw e = raw e univ • κ e := by
  rw [hdensity, ae_withDensity_iff hm] at hgood
  filter_upwards [hgood] with e he
  by_cases hz : raw e univ = 0
  · rw [hz, zero_smul]
    exact Measure.measure_univ_eq_zero.mp hz
  · have ht := (he hz).2.ne
    rw [hnorm e hz ht, smul_smul, ENNReal.mul_inv_cancel hz ht, one_smul]

theorem normalized_factorization {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    (μ : Measure X) (ν : Measure E) (ex : X → E) (hex : Measurable ex)
    (raw : E → Measure X) (κ : Kernel E X) [IsMarkovKernel κ]
    (hm : Measurable (fun e => raw e univ))
    (hfactor : ∀ f : E × X → ℝ≥0∞, Measurable f →
      (∫⁻ z, f (ex z, z) ∂μ) = ∫⁻ e, ∫⁻ z, f (e, z) ∂raw e ∂ν)
    (hgood : ∀ᵐ e ∂μ.map ex, 0 < raw e univ ∧ raw e univ < ⊤)
    (hnorm : ∀ e, raw e univ ≠ 0 → raw e univ ≠ ⊤ →
      κ e = (raw e univ)⁻¹ • raw e)
    (f : E × X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f (ex z, z) ∂μ) = ∫⁻ e, ∫⁻ z, f (e, z) ∂κ e ∂μ.map ex := by
  have hd := exposed_density μ ν ex hex raw hfactor
  have hr := raw_eq_mass_smul_ae μ ν ex raw κ hm hd hgood hnorm
  rw [hfactor f hf, hd,
    lintegral_withDensity_eq_lintegral_mul _ hm hf.lintegral_kernel_prod_right']
  apply lintegral_congr_ae
  filter_upwards [hr] with e he
  rw [he, lintegral_smul_measure, smul_eq_mul, Pi.mul_apply]

theorem disintegration_of_test_identity {X E : Type*}
    [MeasurableSpace X] [MeasurableSpace E]
    (μ : Measure X) (ex : X → E)
    (κ : Kernel E X) [IsMarkovKernel κ]
    (heq : MeasurableSet {q : E × X | ex q.2 = q.1})
    (hidentity : ∀ f : E × X → ℝ≥0∞, Measurable f →
      (∫⁻ z, f (ex z, z) ∂μ) = ∫⁻ e, ∫⁻ z, f (e, z) ∂κ e ∂μ.map ex) :
    μ = (μ.map ex).bind κ ∧ ∀ᵐ e ∂μ.map ex, ∀ᵐ z ∂κ e, ex z = e := by
  classical
  constructor
  · ext A hA
    rw [Measure.bind_apply hA κ.aemeasurable]
    have h := hidentity (fun q => A.indicator (fun _ => 1) q.2)
      ((measurable_const.indicator hA).comp measurable_snd)
    simpa only [lintegral_indicator_const hA, one_mul] using h
  · let B : Set (E × X) := {q | ex q.2 ≠ q.1}
    have hB : MeasurableSet B := heq.compl
    have hF : Measurable (B.indicator (fun _ => (1 : ℝ≥0∞))) :=
      measurable_const.indicator hB
    have hzero : (∫⁻ e, ∫⁻ z, B.indicator (fun _ => (1 : ℝ≥0∞)) (e, z)
        ∂κ e ∂μ.map ex) = 0 := by
      rw [← hidentity _ hF]
      simp [B]
    have hae := (lintegral_eq_zero_iff
      (hF.lintegral_kernel_prod_right' (κ := κ))).mp hzero
    filter_upwards [hae] with e he
    have hinner := (lintegral_eq_zero_iff
      (hF.comp measurable_prodMk_left)).mp he
    filter_upwards [hinner] with z hz
    by_contra hne
    simp [B, hne] at hz

open SFLean.Full.NCRI.Local

theorem disintegration_of_local_nodes
    (hfactor : ReferenceFactorizationStatement)
    (hpositive : NormalizerPositiveStatement)
    (hconditional : ConditionalKernelStatement)
    (hborel : AllocationBorelStatement)
    (hmatching : MatchingBorelStatement) : DisintegrationStatement := by
  intro p hs hconfiguration
  have hex := (hborel p hs).2.2.2.1
  obtain ⟨ν, hν⟩ := hfactor p hs
  obtain ⟨hκ, hmarkov⟩ := hconditional p hs
  let := hmarkov
  apply disintegration_of_test_identity (markedSlab p) (expose p)
    (conditionalKernel p) (exposed_graph_measurable p hex)
  intro f hf
  apply normalized_factorization (markedSlab p) ν (expose p) hex
    (matchingRaw p) (conditionalKernel p) (hmatching p hs univ MeasurableSet.univ)
    hν (hpositive p hs hconfiguration) ?_ f hf
  intro E hz ht
  rw [hκ E, conditionalLaw, ite_eq_left ⟨hz, ht⟩]
  rfl

end SFLean.Full.W.LNX041
