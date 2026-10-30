module

public import SFLean.W.FRONT07S.Representatives

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace SFLean.Full.W.FRONT07S

open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.FRONT07S

theorem summable_norm_of_geometric_tail
    {E : Type*} [NormedAddCommGroup E] (a : ℕ → E)
    (ha : ∀ n, ‖a (n + 1)‖ ≤ 2 * (1 / 2 : ℝ) ^ n) :
    Summable (fun n => ‖a n‖) := by
  apply (summable_nat_add_iff 1).1
  exact Summable.of_nonneg_of_le (fun n => norm_nonneg _) ha
    ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_left 2)

/-- Write the initial approximant followed by its successive differences. -/
def approximationTerms {α E : Type*} [Sub E] (u : ℕ → α → E) : ℕ → α → E
  | 0 => u 0
  | n + 1 => fun x => u (n + 1) x - u n x

theorem approximationTerms_regular
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (u : ℕ → α → E)
    (hu : ∀ n, StronglyMeasurable (u n) ∧ (Set.range (u n)).Countable) :
    ∀ n, StronglyMeasurable (approximationTerms u n) ∧
      (Set.range (approximationTerms u n)).Countable := by
  intro n
  cases n with
  | zero => exact hu 0
  | succ n =>
    refine ⟨(hu (n + 1)).1.sub (hu n).1, ?_⟩
    apply ((hu (n + 1)).2.image2 (hu n).2 (fun x y => x - y)).mono
    rintro _ ⟨x, rfl⟩
    exact ⟨u (n + 1) x, ⟨x, rfl⟩, u n x, ⟨x, rfl⟩, rfl⟩

theorem approximationTerms_tsum
    {α E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (u : ℕ → α → E) (f : α → E)
    (hu : ∀ n x, dist (u n x) (f x) < (1 / 2 : ℝ) ^ n) (x : α) :
    (∑' n, approximationTerms u n x) = f x := by
  have hb : ∀ n, ‖approximationTerms u (n + 1) x‖ ≤ 2 * (1 / 2 : ℝ) ^ n :=
    fast_increments_bound (fun n => u n x) (f x) (fun n => hu n x)
  have hs : Summable (fun n => approximationTerms u n x) :=
    (summable_norm_of_geometric_tail (fun n => approximationTerms u n x) hb).of_norm
  calc
    (∑' n, approximationTerms u n x) = approximationTerms u 0 x +
        ∑' n, approximationTerms u (n + 1) x := hs.tsum_eq_zero_add
    _ = u 0 x + (∑' n, (u (n + 1) x - u n x)) := rfl
    _ = f x := by
      rw [tsum_increments (fun n => u n x) (f x) (fun n => hu n x)]
      abel

theorem countableSeries_measurable
    {g : Geometry} {j : ℕ} (a : ℕ → Config j → Scalar g j)
    (ha : ∀ n, StronglyMeasurable (a n) ∧ (Set.range (a n)).Countable) :
    Measurable (fun p : Config j × Config j => ∑' n, a n p.1 p.2) := by
  let : MeasurableSpace (Scalar g j) := borel _
  let : BorelSpace (Scalar g j) := ⟨rfl⟩
  exact Measurable.tsum fun n =>
    SFLean.Full.W.RESID408.selectedEvaluation_measurable_of_countable_range
      (a n) (ha n).1.measurable (ha n).2

theorem fastSeries_product_ae_of_disagreement
    (h : FastSeriesDisagreementStatement)
    {g : Geometry} {j : ℕ} (a : ℕ → Config j → Scalar g j)
    (ha : ∀ n, StronglyMeasurable (a n) ∧ (Set.range (a n)).Countable)
    (hb : ∀ n Z, ‖a (n + 1) Z‖ ≤ 2 * (1 / 2 : ℝ) ^ n) :
    (fun p : Config j × Config j => (∑' n, a n p.1) p.2)
      =ᵐ[(configLaw g j).prod (configLaw g j)]
        fun p => ∑' n, a n p.1 p.2 := by
  let : SigmaFinite (configLaw g j) := SFLean.Full.W.THW008.configLaw_sigmaFinite g j
  apply SFLean.Full.W.RESID318.ae_eq_prod_of_nullMeasurable_disagreement (h g j a ha hb)
  exact Filter.Eventually.of_forall fun Z =>
    Lp.coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr
      (summable_norm_of_geometric_tail (fun n => a n Z) (fun n => hb n Z)))

/-- The original leaf follows from one explicit series-selector obligation. -/
theorem SelectedEvaluationStatement_of_fastSeries
    (h : FastSeriesDisagreementStatement) :
    SFLean.Full.Contrib.RESID408.SelectedEvaluationStatement := by
  intro g j f hf
  let : SigmaFinite (configLaw g j) := SFLean.Full.W.THW008.configLaw_sigmaFinite g j
  obtain ⟨u, hum, hu⟩ := exists_fast_countable_approx hf.stronglyMeasurable_mk
  let a := approximationTerms u
  have ham := approximationTerms_regular u hum
  have hab : ∀ n Z, ‖a (n + 1) Z‖ ≤ 2 * (1 / 2 : ℝ) ^ n :=
    fun n Z => fast_increments_bound (fun n => u n Z) (hf.mk f Z) (fun n => hu n Z) n
  have hs := fastSeries_product_ae_of_disagreement h a ham hab
  have he : ∀ Z, (∑' n, a n Z) = hf.mk f Z :=
    approximationTerms_tsum u (hf.mk f) hu
  have hm : AEMeasurable
      (fun p : Config j × Config j => hf.mk f p.1 p.2)
      ((configLaw g j).prod (configLaw g j)) := by
    apply (countableSeries_measurable a ham).aemeasurable.congr
    filter_upwards [hs] with p hp
    rw [he p.1] at hp
    exact hp.symm
  have hp : ∀ᵐ p ∂(configLaw g j).prod (configLaw g j), f p.1 = hf.mk f p.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := configLaw g j) (ν := configLaw g j)).ae
      hf.ae_eq_mk
  apply hm.congr
  filter_upwards [hp] with p hep
  exact congrArg (fun w : Scalar g j => w p.2) hep.symm

/-- The fast-series obligation contains exactly the selector issue in the original leaf. -/
theorem FastSeriesDisagreementStatement_of_selectedEvaluation
    (h : SFLean.Full.Contrib.RESID408.SelectedEvaluationStatement) :
    FastSeriesDisagreementStatement := by
  intro g j a ha hb
  have hm : AEStronglyMeasurable (fun Z => ∑' n, a n Z) (configLaw g j) := by
    apply aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun N Z => ∑ n ∈ Finset.range N, a n Z)
    · intro N
      exact (Finset.stronglyMeasurable_fun_sum _
        (fun n _ => (ha n).1)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun Z =>
        (summable_norm_of_geometric_tail (fun n => a n Z)
          (fun n => hb n Z)).of_norm.hasSum.tendsto_sum_nat
  exact (nullMeasurableSet_eq_fun (h g j _ hm)
    (countableSeries_measurable a ha).aemeasurable).compl

theorem selectedEvaluation_iff_fastSeries :
    SFLean.Full.Contrib.RESID408.SelectedEvaluationStatement ↔
      FastSeriesDisagreementStatement :=
  ⟨FastSeriesDisagreementStatement_of_selectedEvaluation,
    SelectedEvaluationStatement_of_fastSeries⟩

/-- Fibrewise identification leaves precisely the product disagreement-set condition. -/
theorem selectedEvaluation_iff_nullMeasurable_disagreement
    {g : Geometry} {j : ℕ} (f : Config j → Scalar g j)
    (K : Config j × Config j → ℂ) (hK : Measurable K)
    (he : ∀ᵐ Z ∂configLaw g j, f Z =ᵐ[configLaw g j] fun X => K (Z, X)) :
    AEMeasurable (fun p : Config j × Config j => f p.1 p.2)
        ((configLaw g j).prod (configLaw g j)) ↔
      NullMeasurableSet {p : Config j × Config j | f p.1 p.2 ≠ K p}
        ((configLaw g j).prod (configLaw g j)) := by
  constructor
  · intro hf
    exact (nullMeasurableSet_eq_fun hf hK.aemeasurable).compl
  · intro hm
    let : SigmaFinite (configLaw g j) := SFLean.Full.W.THW008.configLaw_sigmaFinite g j
    exact hK.aemeasurable.congr
      (SFLean.Full.W.RESID318.ae_eq_prod_of_nullMeasurable_disagreement hm he).symm

/-- Evaluation of the actual fixed representatives is regular on an essential countable range. -/
theorem selectedEvaluation_of_essentially_countable_range
    {g : Geometry} {j : ℕ} (f : Config j → Scalar g j)
    (hf : AEStronglyMeasurable f (configLaw g j))
    (hr : ∃ s : Set (Scalar g j), s.Countable ∧ ∀ᵐ Z ∂configLaw g j, f Z ∈ s) :
    AEMeasurable (fun p : Config j × Config j => f p.1 p.2)
      ((configLaw g j).prod (configLaw g j)) := by
  classical
  let : MeasurableSpace (Scalar g j) := borel _
  let : BorelSpace (Scalar g j) := ⟨rfl⟩
  let : SigmaFinite (configLaw g j) := SFLean.Full.W.THW008.configLaw_sigmaFinite g j
  obtain ⟨s, hsc, hfs⟩ := hr
  let v : Config j → Scalar g j := fun Z => if hf.mk f Z ∈ s then hf.mk f Z else 0
  have hvm : Measurable v :=
    hf.measurable_mk.piecewise (hf.measurable_mk hsc.measurableSet) measurable_const
  have hvr : (Set.range v).Countable := by
    apply (hsc.insert 0).mono
    rintro _ ⟨Z, rfl⟩
    dsimp [v]
    split_ifs with hZ
    · exact Set.mem_insert_of_mem 0 hZ
    · exact Set.mem_insert 0 s
  have he : f =ᵐ[configLaw g j] v := by
    filter_upwards [hf.ae_eq_mk, hfs] with Z hZ hsZ
    simp only [v, ← hZ, ite_eq_left hsZ]
  have hp : ∀ᵐ p ∂(configLaw g j).prod (configLaw g j), f p.1 = v p.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := configLaw g j) (ν := configLaw g j)).ae he
  apply (SFLean.Full.W.RESID408.selectedEvaluation_measurable_of_countable_range
    v hvm hvr).aemeasurable.congr
  filter_upwards [hp] with p hp
  exact congrArg (fun w : Scalar g j => w p.2) hp.symm

end SFLean.Full.W.FRONT07S
