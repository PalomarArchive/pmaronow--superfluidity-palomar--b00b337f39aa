module

public import SFLean.Full.Slabs.Observables
public import SFLean.Statements.Variance.OneSlab

@[expose] public section

/-! The physical OneSlabData and a proved assembly into the frozen L2 theorem.
The marking kernel remains an explicit parameter: Chapter 9 supplies it.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators ProbabilityTheory
namespace SFLean.Full.Slabs
open SFLean.Full.Defs.Paths
open SFLean.Variance
variable {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]

def oneSlabData (G : Gas N X) (hm : SlabKernelMeasurable G) (β δ : Duration) (v : R3)
    {M : Type} [MeasurableSpace M]
    (marking : ProbabilityTheory.Kernel ((Config N X × Config N X) × Slab N X) M) :
    OneSlabData (Decomposed N X β δ) (Cuts N X β δ) ((Unit ⊕ Slab N X))
      (Config N X) (Slab N X) M (Slab N X) (fullCount β δ) where
  Pbar := decomposedLaw G β δ
  C := Prod.fst
  Dj := fullPiece β δ
  R := remainderPiece β δ
  cutPair := fullCuts β δ
  νδ := conditionalKernel G hm δ
  μδ := oneSlabLaw G β δ
  μ := G.law β
  Cat := Cat G β δ
  φ := fun z => scalarPiece G v z.2
  O := scalarPiece G v
  OR := scalarRemainder G v
  marking := marking

def PhysicalInputsStatement : Prop := Physical fun N X _ _ G =>
  ∀ (hm : SlabKernelMeasurable G) (β δ : Duration), δ.val < β.val →
    ∀ (v : R3) (M : Type) [MeasurableSpace M]
      (marking : ProbabilityTheory.Kernel ((Config N X × Config N X) × Slab N X) M),
      ProbabilityTheory.IsMarkovKernel marking → OneSlabInputs (oneSlabData G hm β δ v marking)

def PhysicalVarianceStatement : Prop := Physical fun N X _ _ G =>
  ∀ (hm : SlabKernelMeasurable G) (β δ : Duration), δ.val < β.val → ∀ (v : R3)
    (M : Type) [MeasurableSpace M] [MeasurableSpace.CountablyGenerated M]
    (marking : ProbabilityTheory.Kernel ((Config N X × Config N X) × Slab N X) M),
    ProbabilityTheory.IsMarkovKernel marking →
    ∀ (Q : ProbabilityTheory.Kernel (((Config N X × Config N X) × Slab N X) × M)
      (((Config N X × Config N X) × Slab N X) × M)) (g h : ℝ),
    OneSlabMove (oneSlabData G hm β δ v marking) Q g h →
      MemLp (scalarPiece G v) 2 (G.law β) ∧
      Integrable (fun z => scalarPiece G v z.1.2) (markedLaw (oneSlabData G hm β δ v marking)) ∧
      Integrable (fun z => scalarPiece G v z.1.2) (Q ∘ₘ markedLaw (oneSlabData G hm β δ v marking)) ∧
      0 < h ∧ (fullCount β δ : ℝ) * g ^ 2 / h ≤
        ProbabilityTheory.variance (scalarPiece G v) (G.law β)

end SFLean.Full.Slabs
