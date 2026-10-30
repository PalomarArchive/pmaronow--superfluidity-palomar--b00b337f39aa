module

public import SFLean.Full.Torus.Exposure
public import Mathlib.Probability.Kernel.MeasurableLIntegral

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.LTX025
open SFLean.Full.Torus
open SFLean.Full.Defs.Paths

/-- Encode the two frozen-row branches in a product of standard path spaces. -/
def exposureCode (p : SlabParams) (E : Exposed p) :=
  (E.1, (E.2.1, (E.2.2.1, fun i : Row p =>
    Sum.elim (fun _ : Unit => (false, (i, ContinuousMap.const Time 0)))
      (fun q : Row p × RowPath p => (true, q)) (E.2.2.2 i))))

theorem exposureCode_measurable (p : SlabParams) : Measurable (exposureCode p) := by
  apply Measurable.prodMk measurable_fst
  apply Measurable.prodMk measurable_snd.fst
  apply Measurable.prodMk measurable_snd.snd.fst
  exact measurable_pi_iff.mpr fun i =>
    (measurable_const.sumElim (measurable_const.prodMk measurable_id)).comp
      ((measurable_pi_apply i).comp measurable_snd.snd.snd)

theorem exposureCode_injective (p : SlabParams) : Function.Injective (exposureCode p) := by
  intro E F h
  obtain ⟨hcuts, hbits, hlists, hrows⟩ :=
    (show E.1 = F.1 ∧ E.2.1 = F.2.1 ∧ E.2.2.1 = F.2.2.1 ∧
      (exposureCode p E).2.2.2 = (exposureCode p F).2.2.2 from by
        simpa only [exposureCode, Prod.mk.injEq] using h)
  apply Prod.ext hcuts
  apply Prod.ext hbits
  apply Prod.ext hlists
  funext i
  have hi := congrFun hrows i
  dsimp only [exposureCode] at hi
  cases hE : E.2.2.2 i <;> cases hF : F.2.2.2 i <;>
    simp only [hE, hF, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Sum.inr.injEq,
      Bool.false_eq_true, Bool.true_eq_false, false_and, true_and] at hi ⊢
  exact hi

theorem exposure_graph_measurable (p : SlabParams) (hx : Measurable (expose p)) :
    MeasurableSet {q : Exposed p × Marked p | expose p q.2 = q.1} := by
  have : Countable (LabelList p) := Function.Injective.countable
    (f := LabelList.entries) (by intro a b h; cases a; cases b; cases h; rfl)
  have : Fact (0 < (side p).val) := ⟨(side p).property⟩
  have : BorelSpace (AddCircle (side p).val) := inferInstance
  have : PolishSpace (AddCircle (side p).val) := inferInstance
  have : StandardBorelSpace (Cuts p) := inferInstance
  have : StandardBorelSpace (RowPath p) := inferInstance
  have h := measurableSet_eq_fun
    ((exposureCode_measurable p).comp (hx.comp measurable_snd))
    ((exposureCode_measurable p).comp measurable_fst)
  simpa only [Function.comp_apply, (exposureCode_injective p).eq_iff] using h

theorem factorization_exposed_density (p : SlabParams) (hx : Measurable (expose p))
    (ν : Measure (Exposed p))
    (hfactor : ∀ f : Exposed p × Marked p → ℝ≥0∞, Measurable f →
      (∫⁻ z, f (expose p z, z) ∂markedSlab p) =
        ∫⁻ E, ∫⁻ z, f (E, z) ∂matchingRaw p E ∂ν)
    (hXi : Measurable (Xi p)) : exposedLaw p = ν.withDensity (Xi p) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [exposedLaw, lintegral_map hf hx,
    lintegral_withDensity_eq_lintegral_mul ν hXi hf]
  simpa only [lintegral_const, Pi.mul_apply, Xi, mul_comm] using
    hfactor (fun q => f q.1) (hf.comp measurable_fst)

theorem normalized_lintegral (p : SlabParams) (E : Exposed p)
    (hk : conditionalKernel p E = conditionalLaw p E)
    (hfinite : Xi p E ≠ ⊤) (f : Marked p → ℝ≥0∞) :
    Xi p E * (∫⁻ z, f z ∂conditionalKernel p E) =
      ∫⁻ z, f z ∂matchingRaw p E := by
  by_cases hzero : Xi p E = 0
  · have hraw : matchingRaw p E = 0 := Measure.measure_univ_eq_zero.mp hzero
    simp only [hzero, zero_mul, hraw, lintegral_zero_measure]
  · rw [hk, conditionalLaw, ite_eq_left ⟨hzero, hfinite⟩, lintegral_smul_measure,
      smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel hzero hfinite, one_mul]

theorem ConditionalDisintegrationStatement_holds :
    SFLean.Full.Torus.ConditionalDisintegrationStatement := by
  intro hprob hhalf hexpose hmatching hconditional hpositive hfinite hfactor p hs
  have hx := (hexpose p hs).1
  have hκ := hconditional hmatching hhalf hexpose p hs
  have : ProbabilityTheory.IsMarkovKernel (conditionalKernel p) := hκ.2
  have hXi : Measurable (Xi p) := hmatching hhalf hexpose p hs univ .univ
  obtain ⟨ν, hfac⟩ := hfactor p hs
  have hdensity := factorization_exposed_density p hx ν hfac hXi
  have hgood : ∀ᵐ E ∂ν, Xi p E ≠ 0 → Xi p E ≠ ⊤ := by
    apply (ae_withDensity_iff hXi).mp
    rw [← hdensity]
    filter_upwards [hpositive hprob hhalf hexpose hmatching hfinite hfactor p hs] with E hE
    exact hE.2.ne
  have htest : ∀ f : Exposed p × Marked p → ℝ≥0∞, Measurable f →
      (∫⁻ z, f (expose p z, z) ∂markedSlab p) =
        ∫⁻ E, ∫⁻ z, f (E, z) ∂conditionalKernel p E ∂exposedLaw p := by
    intro f hf
    calc
      _ = ∫⁻ E, ∫⁻ z, f (E, z) ∂matchingRaw p E ∂ν := hfac f hf
      _ = ∫⁻ E, Xi p E * (∫⁻ z, f (E, z) ∂conditionalKernel p E) ∂ν := by
        apply lintegral_congr_ae
        filter_upwards [hgood] with E hE
        have hfin : Xi p E ≠ ⊤ := by
          by_cases hz : Xi p E = 0
          · simp only [hz, ne_eq, ENNReal.zero_ne_top, not_false_eq_true]
          · exact hE hz
        exact (normalized_lintegral p E (hκ.1 E) hfin (fun z => f (E, z))).symm
      _ = ∫⁻ E, ∫⁻ z, f (E, z) ∂conditionalKernel p E ∂ν.withDensity (Xi p) :=
        (lintegral_withDensity_eq_lintegral_mul ν hXi
          (hf.lintegral_kernel_prod_right' (κ := conditionalKernel p))).symm
      _ = _ := by rw [← hdensity]
  constructor
  · apply Measure.ext_of_lintegral
    intro f hf
    rw [Measure.lintegral_bind (conditionalKernel p).measurable.aemeasurable hf.aemeasurable]
    exact htest (fun q => f q.2) (hf.comp measurable_snd)
  · let B : Set (Exposed p × Marked p) := {q | expose p q.2 ≠ q.1}
    have hB : MeasurableSet B := (exposure_graph_measurable p hx).compl
    have hF : Measurable (B.indicator (fun _ => (1 : ℝ≥0∞))) :=
      measurable_const.indicator hB
    have hzero : (∫⁻ E, ∫⁻ z, B.indicator (fun _ => (1 : ℝ≥0∞)) (E, z)
        ∂conditionalKernel p E ∂exposedLaw p) = 0 := by
      rw [← htest _ hF]
      simp only [B, Set.indicator_of_notMem, mem_ofPred_eq, ne_eq, not_true_eq_false,
        not_false_eq_true, lintegral_zero]
    have hae := (lintegral_eq_zero_iff
      (hF.lintegral_kernel_prod_right' (κ := conditionalKernel p))).mp hzero
    filter_upwards [hae] with E hE
    have hz := (lintegral_eq_zero_iff
      (hF.comp measurable_prodMk_left)).mp hE
    filter_upwards [hz] with z hz
    by_contra hne
    simp [Function.comp_apply, B, hne] at hz

end SFLean.Full.W.LTX025
