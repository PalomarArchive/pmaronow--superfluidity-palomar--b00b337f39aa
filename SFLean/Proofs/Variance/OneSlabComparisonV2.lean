module

public import SFLean.Statements.Variance.FixesV2
public import SFLean.Proofs.Variance.OneSlabComparison_Analytic
public import SFLean.Proofs.Variance.OneSlabComparison_Marked

@[expose] public section

/-!
# V2 one-slab comparison in Proposition 5.6

Source: `04-variance.tex:188–191`, `prop:var-one-slab`.
The existing cut-fibre comparison is applied with measurable cut singletons
and the repaired N16 disintegration premise supplied by the V2 contract.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SFLean.Variance

/-- Proposition 5.6 (`prop:var-one-slab`): the repaired N17 comparison,
with precisely the four dependencies of the frozen V2 contract. -/
theorem node_one_slab_comparison_v2 : NodeOneSlabComparisonStatementV2 := by
  intro hFibers hGain hHcr hDis
  intro Ω CSpace RSpace Cut D M Path _ _ _ _ _ _ _ _ _ _ _ n hn A hI Q g h hMove
  have hN := hDis n hn A hI
  obtain ⟨hreg, hc₀, hpart2, hpart3, hmarg, hpart5⟩ := hI
  obtain ⟨hP, hμδ, hμ, hν, hmark, hC, hDj, hR, hcut, hCat, hφ, hO, hOR⟩ := hreg
  let : IsProbabilityMeasure A.Pbar := hP
  let : IsProbabilityMeasure A.μδ := hμδ
  let : IsMarkovKernel A.νδ := hν
  let : IsMarkovKernel A.marking := hmark
  let : IsProbabilityMeasure (markedLaw A) := by unfold markedLaw; infer_instance
  let : IsMarkovKernel (markedFiber A) := hN.1
  obtain ⟨hQ, hPres, hac, hg, hgain, hbound⟩ := hMove
  let : IsMarkovKernel Q := hQ
  have hfin : chiSq (Q ∘ₘ markedLaw A) (markedLaw A) < ∞ :=
    hbound.trans_lt ENNReal.ofReal_lt_top
  let j₀ : Fin n := ⟨0, hn⟩
  have hφ₂ : MemLp A.φ 2 A.μδ := by
    rw [← hmarg j₀]
    exact (memLp_map_measure_iff hφ.aestronglyMeasurable
      (((hcut j₀).comp hC).prodMk (hDj j₀)).aemeasurable).2 (hpart5.2.1 j₀)
  have hf : MemLp (fun z => A.φ z.1) 2 (markedLaw A) := by
    exact hφ₂.comp_measurePreserving
      ⟨measurable_fst, Measure.fst_compProd A.μδ A.marking⟩
  have hcuts : Measurable (cutsOf : (((Cut × Cut) × D) × M) → Cut × Cut) :=
    measurable_fst.fst
  let L := (Q ∘ₘ markedLaw A).rnDeriv (markedLaw A)
  have hLm : Measurable L := Measure.measurable_rnDeriv _ _
  have hL : Q ∘ₘ markedLaw A = (markedLaw A).withDensity L :=
    (Measure.withDensity_rnDeriv_eq _ _ hac).symm
  have hF := hFibers (markedLaw A) cutsOf hcuts (markedFiber A) hN.2.1
    Q hPres L hLm hL
  have : IsProbabilityMeasure ((markedLaw A).map cutsOf) :=
    inferInstance
  have hh := comparison_fiber_hcr hGain hHcr (markedLaw A)
    ((markedLaw A).map cutsOf) (markedFiber A) hN.2.1.2 Q
    (fun z => A.φ z.1) (hφ.comp measurable_fst) hf hac hfin
    (hF.1.mono fun y hy => hy.1)
  refine ⟨hf, hh.1, hfin, ?_⟩
  intro hc j
  dsimp only
  have hv := comparison_marked_variance A hφ ((markedLaw A).map cutsOf)
  have hcutvar := comparison_cut_variance A hc hC hφ j ((hN.2.2.2 hc).2.2.2 j)
  rw [hv, comparison_markedLaw_cuts] at hh
  rw [hcutvar]
  exact hh.2

end SFLean.Variance
