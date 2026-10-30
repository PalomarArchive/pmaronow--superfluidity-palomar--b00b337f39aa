module

public import SFLean.W.RESID408S.Dictionary
public import SFLean.Full.Contrib.RESID408S.Regularity

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SFLean.Full.W.RESID408S

open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.RESID408S

/-- The original leaf follows from the previously exposed evaluation condition. -/
theorem SelectedSeriesRegularityStatement_of_selectedEvaluation
    (h : SFLean.Full.Contrib.RESID408.SelectedEvaluationStatement) :
    SFLean.Full.Contrib.RESID4.SelectedSeriesRegularityStatement :=
  SFLean.Full.W.RESID408.SelectedSeriesRegularityStatement_of_selector h

/-- The sectionwise representative formulation is unconditional. -/
theorem SelectedSeriesRegularityStatementV3_holds :
    SelectedSeriesRegularityStatementV3 := by
  intro g j u c hc hs
  exact ⟨SFLean.Full.W.RESID318.scalarSeries_measurable u c hc,
    hs.mono fun Z hZ => SFLean.Full.W.RESID318.scalarSeries_fibre_ae u c Z hZ⟩

/-- The original series leaf already implies regularity for every measurable L2 family. -/
theorem selectedEvaluation_of_original
    (h : SFLean.Full.Contrib.RESID4.SelectedSeriesRegularityStatement) :
    SFLean.Full.Contrib.RESID408.SelectedEvaluationStatement := by
  intro g j f hf
  let : MeasurableSpace (SFLean.Full.Thermal.Energy.Scalar g j) := borel _
  let : BorelSpace (SFLean.Full.Thermal.Energy.Scalar g j) := ⟨rfl⟩
  let : SigmaFinite (SFLean.Full.Thermal.Energy.configLaw g j) :=
    SFLean.Full.W.THW008.configLaw_sigmaFinite _ _
  obtain ⟨u, c, hc, _, hx⟩ :=
    SFLean.Full.W.RESID408S.stronglyMeasurable_dictionary (hf.mk f) hf.stronglyMeasurable_mk
  have hser := SFLean.Full.W.RESID318.scalarSeries_aestronglyMeasurable_of_disagreement h
    u c hc (Filter.Eventually.of_forall (fun Z => (hx Z).1))
  apply hser.aemeasurable.congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf.ae_eq_mk] with ZX hZX
  exact congrArg (fun v : SFLean.Full.Thermal.Energy.Scalar g j => v ZX.2)
    ((hx ZX.1).2.trans hZX.symm)

/-- General selected evaluation implies the countable-approximation limit condition. -/
theorem selectedLimit_of_selectedEvaluation
    (h : SFLean.Full.Contrib.RESID408.SelectedEvaluationStatement) :
    SFLean.Full.Contrib.RESID408S.SelectedLimitEvaluationStatement := by
  intro g j f q hq _ hlim
  exact h g j f (aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hq n).aestronglyMeasurable) hlim)

/-- Simple approximants reduce general selected evaluation to the explicit limit node. -/
theorem selectedEvaluation_of_limit
    (h : SFLean.Full.Contrib.RESID408S.SelectedLimitEvaluationStatement) :
    SFLean.Full.Contrib.RESID408.SelectedEvaluationStatement := by
  intro g j f hf
  apply h g j f (fun n => hf.stronglyMeasurable_mk.approx n)
    (fun n => (hf.stronglyMeasurable_mk.approx n).stronglyMeasurable)
    (fun n => (hf.stronglyMeasurable_mk.approx n).finite_range.countable)
  filter_upwards [hf.ae_eq_mk] with Z hZ
  simpa only [hZ] using hf.stronglyMeasurable_mk.tendsto_approx Z

/-- Exact reduction of the assigned leaf to the remaining limit-regularity node. -/
theorem SelectedSeriesRegularityStatement_of_limit
    (h : SelectedLimitEvaluationStatement) :
    SFLean.Full.Contrib.RESID4.SelectedSeriesRegularityStatement :=
  SelectedSeriesRegularityStatement_of_selectedEvaluation (selectedEvaluation_of_limit h)

/-- The earlier evaluation node has exactly the logical strength of the original leaf. -/
theorem selectedEvaluation_iff_original :
    SFLean.Full.Contrib.RESID408.SelectedEvaluationStatement ↔
      SFLean.Full.Contrib.RESID4.SelectedSeriesRegularityStatement :=
  ⟨SelectedSeriesRegularityStatement_of_selectedEvaluation, selectedEvaluation_of_original⟩

/-- The remaining node is an equivalent regularity question, with no series in its text. -/
theorem selectedLimit_iff_original :
    SelectedLimitEvaluationStatement ↔
      SFLean.Full.Contrib.RESID4.SelectedSeriesRegularityStatement :=
  ⟨SelectedSeriesRegularityStatement_of_limit,
    fun h => selectedLimit_of_selectedEvaluation (selectedEvaluation_of_original h)⟩

/-- Essential countability suffices for selected evaluation, without a limit premise. -/
theorem selectedEvaluation_of_countable_ae_range
    {g : Geometry} {j : ℕ}
    (f : Config j → Scalar g j)
    (hf : AEStronglyMeasurable f (configLaw g j))
    (s : Set (Scalar g j)) (hs : s.Countable)
    (hmem : ∀ᵐ Z ∂configLaw g j, f Z ∈ s) :
    AEMeasurable (fun ZX : Config j ×
      Config j => f ZX.1 ZX.2)
      ((configLaw g j).prod
        (configLaw g j)) := by
  classical
  let : MeasurableSpace (Scalar g j) := borel _
  let : BorelSpace (Scalar g j) := ⟨rfl⟩
  let : SigmaFinite (configLaw g j) :=
    SFLean.Full.W.THW008.configLaw_sigmaFinite _ _
  let F (Z : Config j) :=
    if hf.mk f Z ∈ s then hf.mk f Z else 0
  have hFm : Measurable F := hf.stronglyMeasurable_mk.measurable.ite
    (hf.stronglyMeasurable_mk.measurable hs.measurableSet) measurable_const
  have hFr : (Set.range F).Countable := by
    apply (hs.insert 0).mono
    rintro v ⟨Z, rfl⟩
    dsimp [F]
    split_ifs with hZ
    · exact Set.mem_insert_of_mem 0 hZ
    · exact Set.mem_insert 0 s
  apply (SFLean.Full.W.RESID408.selectedEvaluation_measurable_of_countable_range F hFm hFr).aemeasurable.congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hf.ae_eq_mk.and hmem)] with ZX hZX
  have hF : F ZX.1 = f ZX.1 := by simp only [F, ← hZX.1, hZX.2, ↓reduceIte]
  exact congrArg (fun v : Scalar g j => v ZX.2) hF

/-- The exact disagreement conclusion holds for a series with countable essential L2 range. -/
theorem selectedSeries_of_countable_ae_range {g : Geometry} {j : ℕ}
    (u : ℕ → Scalar g j) (c : ℕ → Config j → ℂ)
    (hc : ∀ k, Measurable (c k))
    (hs : ∀ᵐ Z ∂configLaw g j, Summable (fun k => ‖c k Z • u k‖))
    (s : Set (Scalar g j)) (hsc : s.Countable)
    (hmem : ∀ᵐ Z ∂configLaw g j, (∑' k, c k Z • u k) ∈ s) :
    NullMeasurableSet
      {ZX : Config j × Config j |
        (∑' k, c k ZX.1 • u k) ZX.2 ≠ ∑' k, c k ZX.1 * u k ZX.2}
      ((configLaw g j).prod (configLaw g j)) := by
  have hm := selectedEvaluation_of_countable_ae_range (fun Z => ∑' k, c k Z • u k)
    (SFLean.Full.W.RESID408.scalarSeries_aestronglyMeasurable u c hc hs) s hsc hmem
  exact (nullMeasurableSet_eq_fun hm
    (SFLean.Full.W.RESID318.scalarSeries_measurable u c hc).aemeasurable).compl

end SFLean.Full.W.RESID408S
