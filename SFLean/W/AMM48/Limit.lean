module

public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace SFLean.Full.W.AMM48

theorem lintegral_boundedContinuous_tendsto
    {α X : Type*} [MeasurableSpace α] [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure α) [IsFiniteMeasure μ]
    {F : ℕ → α → X} {f : α → X} (hF : ∀ n, Measurable (F n))
    (hlim : ∀ a, Tendsto (fun n => F n a) atTop (𝓝 (f a))) (b : X →ᵇ ℝ≥0) :
    Tendsto (fun n => ∫⁻ a, (b (F n a) : ℝ≥0∞) ∂μ) atTop
      (𝓝 (∫⁻ a, (b (f a) : ℝ≥0∞) ∂μ)) := by
  apply tendsto_lintegral_of_dominated_convergence (fun _ => (nndist 0 b : ℝ≥0∞))
  · intro n
    exact b.measurable_coe_ennreal_comp.comp (hF n)
  · intro n
    exact Eventually.of_forall fun a => ENNReal.coe_le_coe.mpr (b.apply_le_nndist_zero _)
  · exact (lintegral_const_lt_top (by finiteness)).ne
  · exact Eventually.of_forall fun a =>
      ENNReal.continuous_coe.continuousAt.tendsto.comp
        (b.continuous.continuousAt.tendsto.comp (hlim a))

theorem map_eq_of_pointwise_limits
    {α β X : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [HasOuterApproxClosed X]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {F : ℕ → α → X} {G : ℕ → β → X} {f : α → X} {g : β → X}
    (hF : ∀ n, Measurable (F n)) (hG : ∀ n, Measurable (G n))
    (hf : Measurable f) (hg : Measurable g)
    (hlimF : ∀ a, Tendsto (fun n => F n a) atTop (𝓝 (f a)))
    (hlimG : ∀ b, Tendsto (fun n => G n b) atTop (𝓝 (g b)))
    (heq : ∀ n, μ.map (F n) = ν.map (G n)) : μ.map f = ν.map g := by
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro b
  rw [lintegral_map b.measurable_coe_ennreal_comp hf,
    lintegral_map b.measurable_coe_ennreal_comp hg]
  have hseq : ∀ n, (∫⁻ a, (b (F n a) : ℝ≥0∞) ∂μ) =
      ∫⁻ a, (b (G n a) : ℝ≥0∞) ∂ν := by
    intro n
    rw [← lintegral_map b.measurable_coe_ennreal_comp (hF n), heq n,
      lintegral_map b.measurable_coe_ennreal_comp (hG n)]
  exact tendsto_nhds_unique (lintegral_boundedContinuous_tendsto μ hF hlimF b)
    ((lintegral_boundedContinuous_tendsto ν hG hlimG b).congr fun n => (hseq n).symm)

theorem map_pair_eq_of_product_tests
    {α β X Y : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ]
    {F : α → X × Y} {G : β → X × Y} (hF : Measurable F) (hG : Measurable G)
    (h : ∀ (f : X → ℝ≥0∞) (g : Y → ℝ≥0∞), Measurable f → Measurable g →
      (∫⁻ a, f (F a).1 * g (F a).2 ∂μ) = ∫⁻ a, f (G a).1 * g (G a).2 ∂ν) :
    μ.map F = ν.map G := by
  apply Measure.ext_prod
  intro s t hs ht
  have heq := h (s.indicator (fun _ => 1)) (t.indicator (fun _ => 1))
    (measurable_const.indicator hs) (measurable_const.indicator ht)
  have hind : ∀ p : X × Y,
      s.indicator (fun _ => (1 : ℝ≥0∞)) p.1 * t.indicator (fun _ => 1) p.2 =
        (s ×ˢ t).indicator (fun _ => 1) p := by
    intro p
    by_cases hx : p.1 ∈ s <;> by_cases hy : p.2 ∈ t <;> simp [hx, hy]
  simp_rw [hind] at heq
  rw [← lintegral_map (measurable_const.indicator (hs.prod ht)) hF,
    ← lintegral_map (measurable_const.indicator (hs.prod ht)) hG] at heq
  simpa only [lintegral_indicator (hs.prod ht), lintegral_one, Measure.restrict_apply,
    MeasurableSet.univ, univ_inter] using heq

end SFLean.Full.W.AMM48
