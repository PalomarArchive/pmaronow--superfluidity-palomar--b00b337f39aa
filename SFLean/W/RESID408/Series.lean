module

public import SFLean.Full.Contrib.RESID408.Selector
public import SFLean.W.RESID318.Series

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace SFLean.Full.W.RESID408

open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.RESID408

/-- The L2-valued sum is almost strongly measurable under the numerical guard. -/
theorem scalarSeries_aestronglyMeasurable {g : Geometry} {j : ℕ}
    (u : ℕ → Scalar g j) (c : ℕ → Config j → ℂ)
    (hc : ∀ k, Measurable (c k))
    (hs : ∀ᵐ Z ∂configLaw g j, Summable (fun k => ‖c k Z • u k‖)) :
    AEStronglyMeasurable (fun Z => ∑' k, c k Z • u k) (configLaw g j) := by
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n Z => ∑ k ∈ Finset.range n, c k Z • u k)
  · intro n
    have ht : ∀ k, StronglyMeasurable (fun Z => c k Z • u k) :=
      fun k => (hc k).stronglyMeasurable.smul_const (u k)
    exact (Finset.stronglyMeasurable_fun_sum _ fun k hk => ht k).aestronglyMeasurable
  · filter_upwards [hs] with Z hZ
    exact hZ.of_norm.hasSum.tendsto_sum_nat

/-- Selector regularity implies the assigned disagreement assertion. -/
theorem SelectedSeriesRegularityStatement_of_selector
    (h : SelectedEvaluationStatement) :
    SFLean.Full.Contrib.RESID4.SelectedSeriesRegularityStatement := by
  intro g j u c hc hs
  have hf := h g j (fun Z => ∑' k, c k Z • u k)
    (scalarSeries_aestronglyMeasurable u c hc hs)
  have hg : AEMeasurable (fun ZX : Config j × Config j =>
      ∑' k, c k ZX.1 * u k ZX.2) ((configLaw g j).prod (configLaw g j)) :=
    (SFLean.Full.W.RESID318.scalarSeries_measurable u c hc).aemeasurable
  exact (nullMeasurableSet_eq_fun hf hg).compl

end SFLean.Full.W.RESID408

namespace SFLean.Full.W.RESID408

open SFLean.Full.Thermal.Energy

/-- A countable-range measurable L2 family has jointly measurable evaluation. -/
theorem selectedEvaluation_measurable_of_countable_range
    {g : Geometry} {j : ℕ} (f : Config j → Scalar g j)
    (hf : @Measurable _ _ _ (borel (Scalar g j)) f) (hr : (Set.range f).Countable) :
    Measurable (fun p : Config j × Config j => f p.1 p.2) := by
  classical
  letI : MeasurableSpace (Scalar g j) := borel _
  letI : BorelSpace (Scalar g j) := ⟨rfl⟩
  letI : Countable (Set.range f) := hr.to_subtype
  intro s hs
  have heq : (fun p : Config j × Config j => f p.1 p.2) ⁻¹' s =
      ⋃ a : Set.range f, {p | f p.1 = a.1} ∩ {p | a.1 p.2 ∈ s} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨⟨f p.1, ⟨p.1, rfl⟩⟩, rfl, h⟩
    · rintro ⟨a, ha, hb⟩
      simpa [ha] using hb
  rw [heq]
  apply MeasurableSet.iUnion
  intro a
  exact ((hf.comp measurable_fst) (measurableSet_singleton a.1)).inter
    (((Lp.stronglyMeasurable a.1).measurable.comp measurable_snd) hs)

/-- The assigned conclusion holds when the L2 sum map has countable range
and is measurable for the Borel structure on scalar L2. -/
theorem selectedSeries_of_countable_range
    {g : Geometry} {j : ℕ} (u : ℕ → Scalar g j) (c : ℕ → Config j → ℂ)
    (hc : ∀ k, Measurable (c k))
    (hm : @Measurable _ _ _ (borel (Scalar g j)) (fun Z => ∑' k, c k Z • u k))
    (hr : (Set.range (fun Z => ∑' k, c k Z • u k)).Countable) :
    NullMeasurableSet
      {ZX : Config j × Config j |
        (∑' k, c k ZX.1 • u k) ZX.2 ≠ ∑' k, c k ZX.1 * u k ZX.2}
      ((configLaw g j).prod (configLaw g j)) := by
  have h1 := selectedEvaluation_measurable_of_countable_range _ hm hr
  have h2 := SFLean.Full.W.RESID318.scalarSeries_measurable u c hc
  exact ((measurableSet_eq_fun h1 h2).compl).nullMeasurableSet

/-- Every such L2 series has a jointly measurable representative whose
sections represent the series for almost every parameter. -/
theorem scalarSeries_joint_representative
    {g : Geometry} {j : ℕ} (u : ℕ → Scalar g j) (c : ℕ → Config j → ℂ)
    (hc : ∀ k, Measurable (c k))
    (hs : ∀ᵐ Z ∂configLaw g j, Summable (fun k => ‖c k Z • u k‖)) :
    ∃ K : Config j × Config j → ℂ, Measurable K ∧
      ∀ᵐ Z ∂configLaw g j,
        (∑' k, c k Z • u k) =ᵐ[configLaw g j] fun X => K (Z, X) := by
  refine ⟨fun p => ∑' k, c k p.1 * u k p.2,
    SFLean.Full.W.RESID318.scalarSeries_measurable u c hc, ?_⟩
  exact hs.mono fun Z hZ => SFLean.Full.W.RESID318.scalarSeries_fibre_ae u c Z hZ

end SFLean.Full.W.RESID408
