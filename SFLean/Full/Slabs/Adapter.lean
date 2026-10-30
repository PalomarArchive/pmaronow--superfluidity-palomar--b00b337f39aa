module

public import SFLean.Full.Slabs.AdapterData
public import SFLean.Proofs.Variance.Final

@[expose] public section

/-! Proved assembly of the explicit physical data into frozen L2. -/
noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators ProbabilityTheory
namespace SFLean.Full.Slabs
open SFLean.Full.Defs.Paths
open SFLean.Variance
variable {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]

theorem inputs_of_nodes (G : Gas N X) (hm : SlabKernelMeasurable G) (β δ : Duration) (v : R3)
    {M : Type} [MeasurableSpace M]
    (marking : ProbabilityTheory.Kernel ((Config N X × Config N X) × Slab N X) M)
    (hmarking : ProbabilityTheory.IsMarkovKernel marking)
    (hP : IsProbabilityMeasure (decomposedLaw G β δ))
    (hδ : IsProbabilityMeasure (oneSlabLaw G β δ))
    (hμ : IsProbabilityMeasure (G.law β))
    (hν : ∀ c, IsProbabilityMeasure (slabLaw G δ c))
    (hD : ∀ j, Measurable (fullPiece (N := N) (X := X) β δ j))
    (hR : Measurable (remainderPiece (N := N) (X := X) β δ))
    (hc : ∀ j, Measurable (fullCuts (N := N) (X := X) β δ j))
    (hCat : Measurable (Cat G β δ)) (hO : Measurable (scalarPiece G v))
    (hOR : Measurable (scalarRemainder (β := β) (δ := δ) G v))
    (hpairs : IdSlabsPart2Holds (oneSlabData G hm β δ v marking) hc)
    (hcat : (decomposedLaw G β δ).map (Cat G β δ) = G.law β)
    (hmarg : ∀ j, (decomposedLaw G β δ).map
      (fun w => (fullCuts β δ j w.1, fullPiece β δ j w)) = oneSlabLaw G β δ)
    (hadd : ∀ᵐ w ∂decomposedLaw G β δ, scalarPiece G v (Cat G β δ w) =
      (∑ j, scalarPiece G v (fullPiece β δ j w)) +
        scalarRemainder G v (w.1, remainderPiece β δ w))
    (hL2 : (∀ j, MemLp (fun w => scalarPiece G v (fullPiece β δ j w)) 2 (decomposedLaw G β δ)) ∧
      MemLp (fun w => scalarRemainder G v (w.1, remainderPiece β δ w)) 2 (decomposedLaw G β δ)) :
    OneSlabInputs (oneSlabData G hm β δ v marking) := by
  have hνK : ProbabilityTheory.IsMarkovKernel (conditionalKernel G hm δ) := ⟨hν⟩
  refine ⟨?_, hc, hpairs, hcat, hmarg, hadd, hL2.1, hL2.2⟩
  exact ⟨hP, hδ, hμ, hνK, hmarking, measurable_fst, hD, hR, hc,
    hCat, hO.comp measurable_snd, hO, hOR⟩

/-- Concrete physical variance and all integrability conclusions, including positivity of h. -/
theorem physical_variance (G : Gas N X) (hm : SlabKernelMeasurable G) (β δ : Duration)
    (hlt : δ.val < β.val) (v : R3)
    [MeasurableSingletonClass (Config N X)]
    [MeasurableSpace.CountablyGenerated (Config N X)]
    [MeasurableSpace.CountablyGenerated (Slab N X)]
    {M : Type} [MeasurableSpace M] [MeasurableSpace.CountablyGenerated M]
    (marking : ProbabilityTheory.Kernel ((Config N X × Config N X) × Slab N X) M)
    (hinputs : OneSlabInputs (oneSlabData G hm β δ v marking))
    (Q : ProbabilityTheory.Kernel (((Config N X × Config N X) × Slab N X) × M)
      (((Config N X × Config N X) × Slab N X) × M))
    (g h : ℝ) (hQ : OneSlabMove (oneSlabData G hm β δ v marking) Q g h) :
    MemLp (scalarPiece G v) 2 (G.law β) ∧
      Integrable (fun z => scalarPiece G v z.1.2)
        (markedLaw (oneSlabData G hm β δ v marking)) ∧
      Integrable (fun z => scalarPiece G v z.1.2)
        (Q ∘ₘ markedLaw (oneSlabData G hm β δ v marking)) ∧
      0 < h ∧ (fullCount β δ : ℝ) * g ^ 2 / h ≤
        ProbabilityTheory.variance (scalarPiece G v) (G.law β) := by
  have hn : 1 ≤ fullCount β δ := by
    unfold fullCount
    exact (Nat.one_le_floor_iff _).2 ((le_div_iff₀ δ.property).2 (by simpa using hlt.le))
  exact prop_var_one_slab_of_import_v2_final (fullCount β δ) hn
    (oneSlabData G hm β δ v marking) hinputs Q g h hQ

end SFLean.Full.Slabs
