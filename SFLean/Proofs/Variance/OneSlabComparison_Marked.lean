module

public import SFLean.Statements.Variance.Nodes
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

/-! Removing marks from the conditional moments in Proposition 5.6. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SFLean.Variance
variable {Ω CSpace RSpace Cut D M Path : Type} [MeasurableSpace Ω]
  [MeasurableSpace CSpace] [MeasurableSpace RSpace] [MeasurableSpace Cut]
  [MeasurableSpace D] [MeasurableSpace M] [MeasurableSpace Path] {n : ℕ}

lemma comparison_markedFiber_fst (A : OneSlabData Ω CSpace RSpace Cut D M Path n)
    [IsMarkovKernel A.νδ] [IsMarkovKernel A.marking] (y : Cut × Cut) :
    ((markedFiber A) y).map Prod.fst = (A.νδ y).map (Prod.mk y) := by
  have : IsMarkovKernel (markedConditional A) := by
    unfold markedConditional
    infer_instance
  unfold markedFiber
  rw [Kernel.map_apply _ (by fun_prop), Measure.map_map measurable_fst (by fun_prop)]
  rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod]
  rw [Measure.map_map (by fun_prop) measurable_prodMk_left]
  change ((markedConditional A) y).map (fun z : D × M => (y, z.1)) = _
  rw [show (fun z : D × M => (y, z.1)) = (Prod.mk y) ∘ Prod.fst from rfl,
    ← Measure.map_map measurable_prodMk_left measurable_fst]
  rw [← Kernel.fst_apply, markedConditional, Kernel.fst_compProd]

lemma comparison_markedFiber_integral (A : OneSlabData Ω CSpace RSpace Cut D M Path n)
    [IsMarkovKernel A.νδ] [IsMarkovKernel A.marking] (y : Cut × Cut)
    (f : (Cut × Cut) × D → ℝ) (hf : Measurable f) :
    (∫ z, f z.1 ∂(markedFiber A y)) = ∫ d, f (y, d) ∂(A.νδ y) := by
  rw [← integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable,
    comparison_markedFiber_fst, integral_map measurable_prodMk_left.aemeasurable
      hf.aestronglyMeasurable]

lemma comparison_marked_variance (A : OneSlabData Ω CSpace RSpace Cut D M Path n)
    [IsMarkovKernel A.νδ] [IsMarkovKernel A.marking] (hφ : Measurable A.φ)
    (ρ : Measure (Cut × Cut)) :
    expCondVar ρ (markedFiber A) (fun z => A.φ z.2.1) =
      expCondVar ρ A.νδ A.φ := by
  unfold expCondVar conditionalMean
  congr 1
  funext y
  rw [comparison_markedFiber_integral A y A.φ hφ]
  exact comparison_markedFiber_integral A y
    (fun s => (A.φ s - ∫ d, A.φ (y, d) ∂(A.νδ y)) ^ 2)
    ((hφ.sub measurable_const).pow_const 2)

lemma comparison_cut_variance (A : OneSlabData Ω CSpace RSpace Cut D M Path n)
    [IsMarkovKernel A.νδ]
    (hc : ∀ j, Measurable (A.cutPair j)) (hC : Measurable A.C)
    (hφ : Measurable A.φ) (j : Fin n)
    (hlaw : A.Pbar.map (fun ω => A.cutPair j (A.C ω)) = A.μδ.map Prod.fst) :
    expCondVar (A.Pbar.map A.C) ((slabReduction A hc).ν j)
      ((slabReduction A hc).O j) = expCondVar (A.μδ.map Prod.fst) A.νδ A.φ := by
  unfold expCondVar conditionalMean slabReduction
  dsimp only
  simp only [Kernel.comap_apply]
  have hm : Measurable (fun y => ∫ d,
      (A.φ (y, d) - ∫ d', A.φ (y, d') ∂(A.νδ y)) ^ 2 ∂(A.νδ y)) := by
    have hmean : Measurable (fun y => ∫ d, A.φ (y, d) ∂(A.νδ y)) :=
      hφ.stronglyMeasurable.integral_kernel_prod_right'.measurable
    exact ((hφ.sub (hmean.comp measurable_fst)).pow_const 2).stronglyMeasurable
      |>.integral_kernel_prod_right' |>.measurable
  rw [← integral_map (hc j).aemeasurable hm.aestronglyMeasurable,
    Measure.map_map (hc j) hC]
  rw [show (A.cutPair j) ∘ A.C = (fun ω => A.cutPair j (A.C ω)) from rfl, hlaw]

lemma comparison_markedLaw_cuts (A : OneSlabData Ω CSpace RSpace Cut D M Path n)
    [IsProbabilityMeasure A.μδ] [IsMarkovKernel A.marking] :
    (markedLaw A).map cutsOf = A.μδ.map Prod.fst := by
  change (A.μδ ⊗ₘ A.marking).map (Prod.fst ∘ Prod.fst) = _
  rw [← Measure.map_map measurable_fst measurable_fst]
  change ((A.μδ ⊗ₘ A.marking).fst).map Prod.fst = _
  rw [Measure.fst_compProd]

end SFLean.Variance
