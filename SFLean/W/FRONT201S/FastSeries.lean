module

public import SFLean.Full.Contrib.FRONT201S.Selector
public import SFLean.W.FRONT201S.JointRepresentative

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace SFLean.Full.W.FRONT201S

open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.FRONT201S

theorem fastSeries_stronglyMeasurable
    {g : Geometry} {j : ℕ} (a : ℕ → Config j → Scalar g j)
    (ha : ∀ n, StronglyMeasurable (a n))
    (hb : ∀ n Z, ‖a (n + 1) Z‖ ≤ 2 * (1 / 2 : ℝ) ^ n) :
    StronglyMeasurable (fun Z => ∑' n, a n Z) := by
  apply stronglyMeasurable_of_tendsto atTop
    (f := fun N Z => ∑ n ∈ Finset.range N, a n Z)
  · intro N
    exact Finset.stronglyMeasurable_fun_sum _ (fun n _ => ha n)
  · rw [tendsto_pi_nhds]
    intro Z
    exact (SFLean.Full.W.FRONT07S.summable_norm_of_geometric_tail
      (fun n => a n Z) (fun n => hb n Z)).of_norm.hasSum.tendsto_sum_nat

/-- Universal regularity pulls back along the law of the L2-valued parameter. -/
theorem selectedEvaluation_of_universalEvaluation
    (h : UniversalEvaluationMeasurabilityStatement) :
    SFLean.Full.Contrib.RESID408.SelectedEvaluationStatement := by
  intro g j f hf
  let : SigmaFinite (configLaw g j) := SFLean.Full.W.THW008.configLaw_sigmaFinite g j
  let : MeasurableSpace (Scalar g j) := borel _
  let : BorelSpace (Scalar g j) := ⟨rfl⟩
  have hq := QuasiMeasurePreserving.prodMap
    (hf.measurable_mk.quasiMeasurePreserving (configLaw g j))
    (Measure.QuasiMeasurePreserving.id (configLaw g j))
  have hm : AEMeasurable
      (fun p : Config j × Config j => hf.mk f p.1 p.2)
      ((configLaw g j).prod (configLaw g j)) :=
    (h g j ((configLaw g j).map (hf.mk f)) inferInstance).comp_quasiMeasurePreserving hq
  have he : ∀ᵐ p ∂(configLaw g j).prod (configLaw g j), f p.1 = hf.mk f p.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := configLaw g j) (ν := configLaw g j)).ae
      hf.ae_eq_mk
  apply hm.congr
  filter_upwards [he] with p hp
  exact congrArg (fun u : Scalar g j => u p.2) hp.symm

/-- A sufficient selector residual for the exact original leaf. -/
theorem FastSeriesDisagreementStatement_of_universalEvaluation
    (h : UniversalEvaluationMeasurabilityStatement) :
    SFLean.Full.Contrib.FRONT07S.FastSeriesDisagreementStatement :=
  SFLean.Full.W.FRONT07S.FastSeriesDisagreementStatement_of_selectedEvaluation
    (selectedEvaluation_of_universalEvaluation h)

/-- With one Borel representative, fibre equality lifts to product equality. -/
theorem fastSeries_product_ae_with_representative
    {g : Geometry} {j : ℕ} (R : Scalar g j × Config j → ℂ)
    (hR : @Measurable _ _ ((borel (Scalar g j)).prod inferInstance) _ R)
    (he : ∀ u : Scalar g j, u =ᵐ[configLaw g j] fun X => R (u, X))
    (a : ℕ → Config j → Scalar g j)
    (ha : ∀ n, StronglyMeasurable (a n) ∧ (Set.range (a n)).Countable)
    (hb : ∀ n Z, ‖a (n + 1) Z‖ ≤ 2 * (1 / 2 : ℝ) ^ n) :
    (fun p : Config j × Config j => R ((∑' n, a n p.1), p.2))
      =ᵐ[(configLaw g j).prod (configLaw g j)]
        fun p => ∑' n, a n p.1 p.2 := by
  let : SigmaFinite (configLaw g j) := SFLean.Full.W.THW008.configLaw_sigmaFinite g j
  let : MeasurableSpace (Scalar g j) := borel _
  let : BorelSpace (Scalar g j) := ⟨rfl⟩
  have hs := fastSeries_stronglyMeasurable a (fun n => (ha n).1) hb
  have hm : Measurable
      (fun p : Config j × Config j => R ((∑' n, a n p.1), p.2)) :=
    hR.comp ((hs.measurable.comp measurable_fst).prodMk measurable_snd)
  have ht := SFLean.Full.W.FRONT07S.countableSeries_measurable a ha
  apply SFLean.Full.W.RESID318.ae_eq_prod_of_nullMeasurable_disagreement
    (measurableSet_eq_fun hm ht).compl.nullMeasurableSet
  exact Eventually.of_forall fun Z => (he _).symm.trans
    (Lp.coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr
      (SFLean.Full.W.FRONT07S.summable_norm_of_geometric_tail
        (fun n => a n Z) (fun n => hb n Z))))

theorem FastSeriesDisagreementStatementV3_holds : FastSeriesDisagreementStatementV3 := by
  intro g j
  obtain ⟨R, hR, he⟩ := exists_borel_representative g j
  exact ⟨R, hR, he, fun a ha hb => fastSeries_product_ae_with_representative R hR he a ha hb⟩

/-- The scalar series is absolutely convergent under the product law. -/
theorem fastSeries_scalar_norm_summable_prod_ae
    {g : Geometry} {j : ℕ} (a : ℕ → Config j → Scalar g j)
    (ha : ∀ n, StronglyMeasurable (a n) ∧ (Set.range (a n)).Countable)
    (hb : ∀ n Z, ‖a (n + 1) Z‖ ≤ 2 * (1 / 2 : ℝ) ^ n) :
    ∀ᵐ p ∂(configLaw g j).prod (configLaw g j), Summable (fun n => ‖a n p.1 p.2‖) := by
  let : SigmaFinite (configLaw g j) := SFLean.Full.W.THW008.configLaw_sigmaFinite g j
  have hm : Measurable (fun p : Config j × Config j => ∑' n, ‖a n p.1 p.2‖ₑ) :=
    Measurable.tsum fun n =>
      (countable_evaluation_measurable (a n) (ha n).1 (ha n).2).enorm
  have hset : MeasurableSet
      {p : Config j × Config j | (∑' n, ‖a n p.1 p.2‖ₑ) ≠ ⊤} :=
    (measurableSet_eq_fun hm measurable_const).compl
  have hf : ∀ᵐ p ∂(configLaw g j).prod (configLaw g j),
      (∑' n, ‖a n p.1 p.2‖ₑ) ≠ ⊤ := by
    apply (Measure.ae_prod_iff_ae_ae hset).2
    apply Eventually.of_forall
    intro Z
    have hs := SFLean.Full.W.FRONT07S.summable_norm_of_geometric_tail
      (fun n => a n Z) (fun n => hb n Z)
    have ht : (∑' n, eLpNorm (fun X => a n Z X) 2 (configLaw g j)) ≠ ⊤ := by
      simpa only [Lp.enorm_def] using tsum_enorm_ne_top_iff_summable_norm.mpr hs
    exact (summable_norm_of_tsum_eLpNorm_ne_top (by norm_num) ht).mono
      fun X hX => tsum_enorm_ne_top_iff_summable_norm.mpr hX
  exact hf.mono fun p hp => tsum_enorm_ne_top_iff_summable_norm.mp hp

/-- The exact original conclusion holds in the zero-particle sector. -/
theorem fastSeries_disagreement_zero (g : Geometry)
    (a : ℕ → Config 0 → Scalar g 0)
    (ha : ∀ n, StronglyMeasurable (a n) ∧ (Set.range (a n)).Countable) :
    NullMeasurableSet
      {p : Config 0 × Config 0 | (∑' n, a n p.1) p.2 ≠ ∑' n, a n p.1 p.2}
      ((configLaw g 0).prod (configLaw g 0)) := by
  let : MeasurableSpace (Scalar g 0) := borel _
  let : BorelSpace (Scalar g 0) := ⟨rfl⟩
  have hs : (Set.range (fun Z => ∑' n, a n Z)).Countable := Set.to_countable _
  have hm : @Measurable _ _ _ (borel (Scalar g 0)) (fun Z => ∑' n, a n Z) :=
    measurable_of_countable _
  have he := SFLean.Full.W.RESID408.selectedEvaluation_measurable_of_countable_range _ hm hs
  exact (measurableSet_eq_fun he
    (SFLean.Full.W.FRONT07S.countableSeries_measurable a ha)).compl.nullMeasurableSet

end SFLean.Full.W.FRONT201S
