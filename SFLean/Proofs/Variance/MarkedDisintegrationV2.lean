module

public import SFLean.Statements.Variance.FixesV2
public import Mathlib.Probability.Kernel.Composition.MeasureComp

@[expose] public section

/-!
# Explicit marked disintegration for Proposition 5.6
Source: `04-variance.tex:184–190` and Proposition 3.17(2),(4),(5).
The cut-singleton hypothesis ensures literal concentration on each fixed-cut fibre.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SFLean.Variance

/-- Push the conditioning coordinate through a kernel pulled back along that coordinate. -/
lemma marked_v2_map_compProd_comap {X Y Z : Type} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] (ρ : Measure X) [SFinite ρ]
    (κ : Kernel Y Z) [IsSFiniteKernel κ] (f : X → Y) (hf : Measurable f) :
    (ρ ⊗ₘ κ.comap f hf).map (fun z => (f z.1, z.2)) = ρ.map f ⊗ₘ κ := by
  ext s hs
  have hm : Measurable (fun z : X × Z => (f z.1, z.2)) := by fun_prop
  rw [Measure.map_apply hm hs,
    Measure.compProd_apply (hs.preimage (by fun_prop)), Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
  rfl

variable {Ω CSpace RSpace Cut D M Path : Type} [MeasurableSpace Ω]
  [MeasurableSpace CSpace] [MeasurableSpace RSpace] [MeasurableSpace Cut]
  [MeasurableSpace D] [MeasurableSpace M] [MeasurableSpace Path] {n : ℕ}

/-- Each slab's cut law is the cut marginal of the supplied one-slab law. -/
lemma marked_v2_cut_marginal (A : OneSlabData Ω CSpace RSpace Cut D M Path n)
    (hI : OneSlabInputs A) (j : Fin n) :
    A.Pbar.map (fun ω => A.cutPair j (A.C ω)) = A.μδ.map Prod.fst := by
  rcases hI with ⟨hr, hc, h2, h3, h4, h5⟩
  have hm : Measurable (fun ω => (A.cutPair j (A.C ω), A.Dj j ω)) :=
    ((hc j).comp hr.2.2.2.2.2.1).prodMk (hr.2.2.2.2.2.2.1 j)
  rw [← h4 j, Measure.map_map measurable_fst hm]
  rfl

/-- A nonempty slab family identifies the supplied law as its cut marginal times its kernel. -/
lemma marked_v2_unmarked_law (hn : 1 ≤ n)
    (A : OneSlabData Ω CSpace RSpace Cut D M Path n) (hI : OneSlabInputs A) :
    A.μδ = A.μδ.map Prod.fst ⊗ₘ A.νδ := by
  have hr := hI.1
  have : IsProbabilityMeasure A.Pbar := hr.1
  have : IsMarkovKernel A.νδ := hr.2.2.2.1
  rcases hI.2 with ⟨hc, h2, h3, h4, h5⟩
  let j : Fin n := ⟨0, by omega⟩
  calc
    A.μδ = A.Pbar.map (fun ω => (A.cutPair j (A.C ω), A.Dj j ω)) := (h4 j).symm
    _ = (A.Pbar.map (fun ω => (A.C ω, A.Dj j ω))).map
        (fun z => (A.cutPair j z.1, z.2)) := by
      rw [Measure.map_map (by fun_prop) (hr.2.2.2.2.2.1.prodMk (hr.2.2.2.2.2.2.1 j))]
      rfl
    _ = (A.Pbar.map A.C).map (A.cutPair j) ⊗ₘ A.νδ := by
      rw [h2.1 j, marked_v2_map_compProd_comap _ _ _ (hc j)]
    _ = A.Pbar.map (fun ω => A.cutPair j (A.C ω)) ⊗ₘ A.νδ := by
      rw [Measure.map_map (hc j) hr.2.2.2.2.2.1]
      rfl
    _ = A.μδ.map Prod.fst ⊗ₘ A.νδ := by rw [marked_v2_cut_marginal A hI j]

/-- All unmarked regularity, second moments and pairwise laws pass to the frozen reduction. -/
lemma marked_v2_slab_reduction (A : OneSlabData Ω CSpace RSpace Cut D M Path n)
    (hI : OneSlabInputs A) (hc : ∀ j, Measurable (A.cutPair j)) :
    SlabRegular (slabReduction A hc) ∧ SlabL2 (slabReduction A hc) ∧
      SlabPairwise (slabReduction A hc) := by
  have hr := hI.1
  have : IsMarkovKernel A.νδ := hr.2.2.2.1
  rcases hI.2 with ⟨hc', h2, h3, h4, h5⟩
  refine ⟨?_, ⟨h5.2.1, h5.2.2⟩, h2.2⟩
  refine ⟨hr.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1,
    (fun j => show IsMarkovKernel (A.νδ.comap (A.cutPair j) (hc j)) from inferInstance), h2.1, ?_, hr.2.2.2.2.2.2.2.2.2.2.2.2⟩
  intro j
  exact hr.2.2.2.2.2.2.2.2.2.2.1.comp ((hc j |>.comp measurable_fst).prodMk measurable_snd)

/-- The explicit marked fibre is a probability kernel. -/
lemma marked_v2_fiber_markov (A : OneSlabData Ω CSpace RSpace Cut D M Path n)
    (hI : OneSlabInputs A) : IsMarkovKernel (markedFiber A) := by
  have : IsMarkovKernel A.νδ := hI.1.2.2.2.1
  have : IsMarkovKernel A.marking := hI.1.2.2.2.2.1
  unfold markedFiber markedConditional
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- Forgetting marks leaves the one-slab cut marginal unchanged. -/
lemma marked_v2_marked_cut_law (A : OneSlabData Ω CSpace RSpace Cut D M Path n)
    (hI : OneSlabInputs A) : (markedLaw A).map cutsOf = A.μδ.map Prod.fst := by
  have : IsProbabilityMeasure A.μδ := hI.1.2.1
  have : IsMarkovKernel A.marking := hI.1.2.2.2.2.1
  change (A.μδ ⊗ₘ A.marking).map (Prod.fst ∘ Prod.fst) = _
  rw [← Measure.map_map measurable_fst measurable_fst]
  change (A.μδ ⊗ₘ A.marking).fst.map Prod.fst = _
  rw [Measure.fst_compProd]

/-- Integrating the explicit marked fibres reconstructs the marked law. -/
lemma marked_v2_reconstruction (hn : 1 ≤ n)
    (A : OneSlabData Ω CSpace RSpace Cut D M Path n) (hI : OneSlabInputs A) :
    markedFiber A ∘ₘ (markedLaw A).map cutsOf = markedLaw A := by
  have : IsProbabilityMeasure A.μδ := hI.1.2.1
  have : IsMarkovKernel A.νδ := hI.1.2.2.2.1
  have : IsMarkovKernel A.marking := hI.1.2.2.2.2.1
  rw [marked_v2_marked_cut_law A hI]
  unfold markedFiber markedConditional
  rw [← Measure.map_comp _ _ (by fun_prop), ← Measure.compProd_eq_comp_prod]
  change ((A.μδ.map Prod.fst) ⊗ₘ (A.νδ ⊗ₖ A.marking)).map
    MeasurableEquiv.prodAssoc.symm = A.μδ ⊗ₘ A.marking
  rw [Measure.compProd_assoc, ← marked_v2_unmarked_law hn A hI]

/-- Every marked fibre is concentrated on its literal fixed cut pair. -/
lemma marked_v2_fiber_concentration [MeasurableSingletonClass Cut]
    (A : OneSlabData Ω CSpace RSpace Cut D M Path n) (hI : OneSlabInputs A)
    (y : Cut × Cut) : ∀ᵐ z ∂(markedFiber A y), cutsOf z = y := by
  have : IsMarkovKernel A.νδ := hI.1.2.2.2.1
  have : IsMarkovKernel A.marking := hI.1.2.2.2.2.1
  let f : (Cut × Cut) × (D × M) → ((Cut × Cut) × D) × M :=
    fun z => ((z.1, z.2.1), z.2.2)
  have hf : Measurable f := by fun_prop
  have hs : MeasurableSet {z : ((Cut × Cut) × D) × M | cutsOf z = y} :=
    (measurable_fst.comp measurable_fst) (measurableSet_singleton y)
  change ∀ᵐ z ∂((Kernel.id ×ₖ markedConditional A).map f y), cutsOf z = y
  rw [Kernel.map_apply _ hf, ae_map_iff hf.aemeasurable hs]
  change ∀ᵐ z ∂((Kernel.id ×ₖ markedConditional A) y), z.1 = y
  unfold markedConditional
  rw [Kernel.prod_apply]
  apply (Measure.ae_prod_iff_ae_ae ((measurableSet_singleton y).preimage measurable_fst)).2
  rw [Kernel.id_apply]
  filter_upwards [ae_eq_dirac (fun x : Cut × Cut => x)] with x hx
  exact Filter.Eventually.of_forall fun _ => hx

/-- N16V2: the exact repaired marked disintegration node. -/
theorem node_marked_disintegration_v2 : NodeMarkedDisintegrationStatementV2 := by
  intro Ω CSpace RSpace Cut D M Path _ _ _ _ _ _ _ _ n hn A hI
  refine ⟨marked_v2_fiber_markov A hI, ⟨?_, marked_v2_reconstruction hn A hI⟩,
    marked_v2_unmarked_law hn A hI, ?_⟩
  · exact Filter.Eventually.of_forall (marked_v2_fiber_concentration A hI)
  · intro hc
    obtain ⟨hr, hL2, hp⟩ := marked_v2_slab_reduction A hI hc
    exact ⟨hr, hL2, hp, marked_v2_cut_marginal A hI⟩

end SFLean.Variance
