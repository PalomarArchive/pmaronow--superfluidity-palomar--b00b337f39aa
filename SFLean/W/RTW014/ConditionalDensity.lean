module

public import SFLean.Full.Routes.GeneralDyadic
public import SFLean.W.RTW014.ProductDomination
public import SFLean.W.RTW014.BoundedDensity
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal Classical

namespace SFLean.Full.W.RTW014

open SFLean.Full.Routes

/-- Construct the density on the product with the past sigma-algebra, and identify section
integrals by uniqueness of nonnegative conditional expectations. -/
theorem ConditionalDensityFromDominationStatement_holds :
    SFLean.Full.Routes.ConditionalDensityFromDominationStatement := by
  intro Ω m μ F Z c hμ hF hZ hc hd
  let := hμ
  let C : ℝ≥0 := ⟨c, hc⟩
  have hC : (C : ℝ≥0∞) = ENNReal.ofReal c := by
    exact (ENNReal.ofReal_eq_coe_nnreal hc).symm
  have : SigmaFinite planeLaw := by unfold planeLaw; infer_instance
  let μF : @Measure Ω F := μ.trim hF
  let J : @Measure (Ω × (Fin 2 → ℝ)) (F.prod inferInstance) :=
    @Measure.map Ω _ m (F.prod inferInstance) (fun ω => (ω, Z ω)) μ
  have hmap : @Measurable Ω _ m (F.prod inferInstance) (fun ω => (ω, Z ω)) :=
    (measurable_id'' hF).prodMk hZ
  have : @IsProbabilityMeasure _ (F.prod inferInstance) J := by
    dsimp [J]
    infer_instance
  have hdom : J ≤ @Measure.prod Ω (Fin 2 → ℝ) F inferInstance (C • μF) planeLaw := by
    let : MeasurableSpace Ω := F
    apply measure_le_product
    intro A E hA hE
    rw [Measure.map_apply hmap (hA.prod hE), Measure.coe_nnreal_smul_apply,
      show μF A = μ A from trim_measurableSet_eq hF hA, hC]
    exact hd A hA E hE
  have hdom' : J ≤ ENNReal.ofReal c •
      @Measure.prod Ω (Fin 2 → ℝ) F inferInstance μF planeLaw := by
    simpa only [Measure.prod_smul_left, ← Measure.coe_nnreal_smul, hC] using hdom
  obtain ⟨f, hfm, hfb, hfJ⟩ := exists_bounded_density (ENNReal.ofReal c) hdom'
  have hcond : ∀ E : Set (Fin 2 → ℝ), MeasurableSet E → ∀ᵐ ω ∂μ,
      ENNReal.ofReal (condExp F μ (fun a => if Z a ∈ E then (1:ℝ) else 0) ω) =
        ∫⁻ z in E, f (ω,z) ∂planeLaw := by
    intro E hE
    have hsection : @Measurable Ω ℝ≥0∞ F inferInstance
        (fun ω => ∫⁻ z in E, f (ω,z) ∂planeLaw) := by
      let : MeasurableSpace Ω := F
      exact hfm.lintegral_prod_right'
    have hsectionCE : (fun ω => ∫⁻ z in E, f (ω,z) ∂planeLaw) =ᵐ[μ]
        condLExp F μ (fun ω => if Z ω ∈ E then (1 : ℝ≥0∞) else 0) := by
      apply ae_eq_condLExp hF μ _ hsection
      intro A hA
      rw [← setLIntegral_trim hF hsection hA,
        ← setLIntegral_prod f hfm.aemeasurable.restrict,
        ← withDensity_apply f (hA.prod hE), hfJ,
        Measure.map_apply hmap (hA.prod hE)]
      change μ (A ∩ Z ⁻¹' E) =
        ∫⁻ ω in A, (Z ⁻¹' E).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ
      rw [lintegral_indicator (hZ hE)]
      simp only [lintegral_one, Measure.restrict_apply_univ,
        Measure.restrict_apply (hZ hE), inter_comm]
    have hind : Integrable (fun ω => if Z ω ∈ E then (1 : ℝ) else 0) μ := by
      exact (integrable_const (1 : ℝ)).indicator (hZ hE)
    have hnonneg : 0 ≤ᵐ[μ] (fun ω => if Z ω ∈ E then (1 : ℝ) else 0) := by
      filter_upwards [] with ω
      split_ifs <;> norm_num
    have hbridge : condLExp F μ (fun ω => if Z ω ∈ E then (1 : ℝ≥0∞) else 0) =ᵐ[μ]
        (fun ω => ENNReal.ofReal
          (condExp F μ (fun a => if Z a ∈ E then (1 : ℝ) else 0) ω)) := by
      simpa only [apply_ite, ENNReal.ofReal_one, ENNReal.ofReal_zero]
        using condLExp_ofReal F hind hnonneg
    filter_upwards [hsectionCE, hbridge] with ω hω hb
    exact hb.symm.trans hω.symm
  refine ⟨f, hfm, fun ω z => hfb (ω,z), ?_, hcond⟩
  filter_upwards [hcond univ MeasurableSet.univ] with ω hω
  simpa only [mem_univ, ite_true, condExp_const hF, ENNReal.ofReal_one,
    Measure.restrict_univ] using hω.symm

end SFLean.Full.W.RTW014
