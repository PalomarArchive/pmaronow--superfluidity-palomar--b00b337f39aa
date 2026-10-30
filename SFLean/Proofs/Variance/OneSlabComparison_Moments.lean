module

public import SFLean.Statements.Variance.Nodes
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

/-!
# Mark removal and transfer of the conditional second moment

The observable ignores the marks, so its conditional moments agree with those
of the unmarked slab under the original cut marginal.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SFLean.Variance

variable {Ω CSpace RSpace Cut D M Path : Type} [MeasurableSpace Ω]
  [MeasurableSpace CSpace] [MeasurableSpace RSpace] [MeasurableSpace Cut]
  [MeasurableSpace D] [MeasurableSpace M] [MeasurableSpace Path] {n : ℕ}

/-- Forgetting the marks in a conditional fibre restores the unmarked law. -/
lemma one_slab_fiber_fst (A : OneSlabData Ω CSpace RSpace Cut D M Path n)
    [IsMarkovKernel A.νδ] [IsMarkovKernel A.marking] :
    (markedFiber A).fst = Kernel.id ×ₖ A.νδ := by
  have : IsMarkovKernel (markedConditional A) :=
    inferInstanceAs (IsMarkovKernel (A.νδ ⊗ₖ A.marking))
  rw [markedFiber, Kernel.fst_map_prod _ (by fun_prop)]
  change (Kernel.id ×ₖ markedConditional A).map (Prod.map id Prod.fst) = _
  rw [← Kernel.map_prod_map _ _ measurable_id measurable_fst, Kernel.map_id,
    ← Kernel.fst_eq, markedConditional, Kernel.fst_compProd]

/-- Integrable scalar fibre observables that ignore marks keep their integrals. -/
lemma one_slab_fiber_integral (A : OneSlabData Ω CSpace RSpace Cut D M Path n)
    [IsMarkovKernel A.νδ] [IsMarkovKernel A.marking]
    (f : (Cut × Cut) × D → ℝ) (hf : Measurable f) (c : Cut × Cut)
    (hi : Integrable (fun d => f (c, d)) (A.νδ c)) :
    Integrable (fun z => f z.1) (markedFiber A c) ∧
    (∫ z, f z.1 ∂(markedFiber A c)) = ∫ d, f (c, d) ∂(A.νδ c) := by
  have hm : (markedFiber A c).map Prod.fst = (A.νδ c).map (Prod.mk c) := by
    rw [← Kernel.fst_apply, one_slab_fiber_fst, Kernel.prod_apply,
      Kernel.id_apply, Measure.dirac_prod]
  have hi' : Integrable f ((markedFiber A c).map Prod.fst) := by
    rw [hm]
    exact (integrable_map_measure hf.aestronglyMeasurable
      measurable_prodMk_left.aemeasurable).2 hi
  refine ⟨(integrable_map_measure hf.aestronglyMeasurable
    measurable_fst.aemeasurable).1 hi', ?_⟩
  rw [← integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable,
    hm, integral_map measurable_prodMk_left.aemeasurable hf.aestronglyMeasurable]

/-- The cut marginal of the marked law is the unmarked cut marginal. -/
lemma one_slab_marked_cuts (A : OneSlabData Ω CSpace RSpace Cut D M Path n)
    [IsProbabilityMeasure A.μδ] [IsMarkovKernel A.marking] :
    (markedLaw A).map cutsOf = A.μδ.map Prod.fst := by
  change (A.μδ ⊗ₘ A.marking).map (Prod.fst ∘ Prod.fst) = _
  rw [← Measure.map_map measurable_fst measurable_fst]
  change (A.μδ ⊗ₘ A.marking).fst.map Prod.fst = _
  rw [Measure.fst_compProd]

/-- The common unmarked marginal inherits the original slab's second moment. -/
lemma one_slab_unmarked_memLp (A : OneSlabData Ω CSpace RSpace Cut D M Path n)
    (hi : OneSlabInputs A) (j : Fin n) : MemLp A.φ 2 A.μδ := by
  obtain ⟨hc, _, _, hm, h2⟩ := hi.2
  have hφm : Measurable A.φ := hi.1.2.2.2.2.2.2.2.2.2.2.1
  rw [← hm j]
  exact (memLp_map_measure_iff hφm.aestronglyMeasurable
    (((hc j).comp hi.1.2.2.2.2.2.1).prodMk (hi.1.2.2.2.2.2.2.1 j)).aemeasurable).2
    (h2.2.1 j)

/-- Square integrability passes from any original slab to the marked marginal. -/
lemma one_slab_marked_memLp (A : OneSlabData Ω CSpace RSpace Cut D M Path n)
    (hi : OneSlabInputs A) (j : Fin n) :
    MemLp (fun z => A.φ z.1) 2 (markedLaw A) := by
  have : IsProbabilityMeasure A.μδ := hi.1.2.1
  have : IsMarkovKernel A.marking := hi.1.2.2.2.2.1
  have hfst : (markedLaw A).map Prod.fst = A.μδ := by
    change (A.μδ ⊗ₘ A.marking).fst = _
    exact Measure.fst_compProd _ _
  exact (one_slab_unmarked_memLp A hi j).comp_measurePreserving ⟨measurable_fst, hfst⟩

/-- Conditional variances agree after removing marks and pulling back the cut law. -/
lemma one_slab_condvar_transfer (A : OneSlabData Ω CSpace RSpace Cut D M Path n)
    (hr : OneSlabRegular A) (h2 : MemLp A.φ 2 A.μδ)
    (hLaw : A.μδ = (A.μδ.map Prod.fst) ⊗ₘ A.νδ)
    (hc : ∀ j, Measurable (A.cutPair j)) (j : Fin n)
    (hm : A.Pbar.map (fun ω => A.cutPair j (A.C ω)) = A.μδ.map Prod.fst) :
    expCondVar ((markedLaw A).map cutsOf) (markedFiber A) (fun z => A.φ z.2.1) =
      expCondVar (A.Pbar.map A.C) ((slabReduction A hc).ν j)
        ((slabReduction A hc).O j) := by
  have : IsProbabilityMeasure A.μδ := hr.2.1
  have : IsMarkovKernel A.νδ := hr.2.2.2.1
  have : IsMarkovKernel A.marking := hr.2.2.2.2.1
  have hφ : Measurable A.φ := hr.2.2.2.2.2.2.2.2.2.2.1
  let m : Cut × Cut → ℝ := fun c => ∫ d, A.φ (c, d) ∂(A.νδ c)
  have hmm : Measurable m := hφ.stronglyMeasurable.integral_kernel_prod_right'.measurable
  let V : Cut × Cut → ℝ := fun c => ∫ d, (A.φ (c, d) - m c) ^ 2 ∂(A.νδ c)
  have hV : Measurable V :=
    ((hφ.sub (hmm.comp measurable_fst)).pow_const 2).stronglyMeasurable.integral_kernel_prod_right'.measurable
  rw [hLaw] at h2
  have hint := h2.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hfirst := ((Measure.integrable_compProd_iff hint.aestronglyMeasurable).1 hint).1
  have hsecond := ((Measure.integrable_compProd_iff h2.integrable_sq.aestronglyMeasurable).1
    h2.integrable_sq).1
  have hmean : ∀ᵐ c ∂(A.μδ.map Prod.fst),
      conditionalMean (markedFiber A) (fun z => A.φ z.2.1) c = m c := by
    filter_upwards [hfirst] with c hci
    exact (one_slab_fiber_integral A A.φ hφ c hci).2
  have hvar : ∀ᵐ c ∂(A.μδ.map Prod.fst),
      (∫ z, (A.φ z.1 - conditionalMean (markedFiber A) (fun z => A.φ z.2.1) c) ^ 2
        ∂(markedFiber A c)) = V c := by
    filter_upwards [hmean, hsecond] with c hcm hc2
    rw [hcm]
    have h2c : MemLp (fun d => A.φ (c, d)) 2 (A.νδ c) :=
      (memLp_two_iff_integrable_sq (hφ.comp measurable_prodMk_left).aestronglyMeasurable).2 hc2
    exact (one_slab_fiber_integral A (fun s => (A.φ s - m c) ^ 2)
      ((hφ.sub_const _).pow_const 2) c (h2c.sub (memLp_const (m c))).integrable_sq).2
  unfold expCondVar
  rw [one_slab_marked_cuts]
  calc
    _ = ∫ c, V c ∂(A.μδ.map Prod.fst) := integral_congr_ae hvar
    _ = _ := by
      rw [← hm]
      change (∫ c, V c ∂(A.Pbar.map (A.cutPair j ∘ A.C))) = _
      rw [← Measure.map_map (hc j) hr.2.2.2.2.2.1,
        integral_map (hc j).aemeasurable hV.aestronglyMeasurable]
      rfl

end SFLean.Variance
