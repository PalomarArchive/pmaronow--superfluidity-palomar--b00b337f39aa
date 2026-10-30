module

public import SFLean.Statements.Variance.Nodes

@[expose] public section

/-!
# Measurable-cut repairs for the Proposition 5.6 branch
Source: Proposition 5.6 (`prop:var-one-slab`), `04-variance.tex:173–192`.
W2-N16 refutes literal fibre concentration on an indiscrete two-point cut space.
The only new space hypothesis is measurable singletons on `Cut`; all data and conclusions remain
unchanged. Node dependencies are propagated to their V2 contracts. Published files are untouched.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SFLean.Variance

/-- N16, Proposition 5.6 (`prop:var-one-slab`): V2 of the explicit marked disintegration.
Differs from the frozen version only by `[MeasurableSingletonClass Cut]`.
standard Borel ⇒ measurable singletons; the frozen version is too general: counterexample in W2-N16. -/
def MarkedDisintegrationStatementV2 : Prop :=
  ∀ {Ω CSpace RSpace Cut D M Path : Type} [MeasurableSpace Ω]
    [MeasurableSpace CSpace] [MeasurableSpace RSpace] [MeasurableSpace Cut] [MeasurableSingletonClass Cut]
    [MeasurableSpace D] [MeasurableSpace M] [MeasurableSpace Path]
    (n : ℕ), 1 ≤ n → ∀ (A : OneSlabData Ω CSpace RSpace Cut D M Path n),
    OneSlabInputs A →
    IsMarkovKernel (markedFiber A) ∧ DisintegrationHolds (markedLaw A) cutsOf (markedFiber A) ∧
    A.μδ = (A.μδ.map Prod.fst) ⊗ₘ A.νδ ∧
    ∀ hc : ∀ j, Measurable (A.cutPair j),
      SlabRegular (slabReduction A hc) ∧ SlabL2 (slabReduction A hc) ∧
      SlabPairwise (slabReduction A hc) ∧
      ∀ j, A.Pbar.map (fun ω => A.cutPair j (A.C ω)) = A.μδ.map Prod.fst

/-- N17, Proposition 5.6 (`prop:var-one-slab`): V2 of the marked comparison.
Differs from the frozen version only by `[MeasurableSingletonClass Cut]`.
standard Borel ⇒ measurable singletons; the frozen version is too general: counterexample in W2-N16. -/
def OneSlabComparisonStatementV2 : Prop :=
  ∀ {Ω CSpace RSpace Cut D M Path : Type} [MeasurableSpace Ω]
    [MeasurableSpace CSpace] [MeasurableSpace RSpace] [MeasurableSpace Cut] [MeasurableSingletonClass Cut]
    [MeasurableSpace D] [MeasurableSpace M] [MeasurableSpace Path]
    [MeasurableSpace.CountablyGenerated Cut] [MeasurableSpace.CountablyGenerated D]
    [MeasurableSpace.CountablyGenerated M] (n : ℕ), 1 ≤ n →
    ∀ (A : OneSlabData Ω CSpace RSpace Cut D M Path n), OneSlabInputs A →
    ∀ (Q : Kernel (((Cut × Cut) × D) × M) (((Cut × Cut) × D) × M)) (g h : ℝ),
    OneSlabMove A Q g h →
    MemLp (fun z => A.φ z.1) 2 (markedLaw A) ∧
    Integrable (fun z => A.φ z.1) (Q ∘ₘ markedLaw A) ∧
    chiSq (Q ∘ₘ markedLaw A) (markedLaw A) < ∞ ∧
    ∀ (hc : ∀ j, Measurable (A.cutPair j)) (j : Fin n),
    let S := slabReduction A hc
    (meanGain (markedLaw A) Q (fun z => A.φ z.1)) ^ 2 ≤
      (chiSq (Q ∘ₘ markedLaw A) (markedLaw A)).toReal *
        expCondVar (A.Pbar.map A.C) (S.ν j) (S.O j)

/-- N18 conclusion, Proposition 5.6 (`eq:var-one-slab`): V2 of the generalized core.
Differs from the frozen version only by `[MeasurableSingletonClass Cut]`.
standard Borel ⇒ measurable singletons; the frozen version is too general: counterexample in W2-N16. -/
def PropVarOneSlabCoreStatementV2 : Prop :=
  ∀ {Ω CSpace RSpace Cut D M Path : Type} [MeasurableSpace Ω]
    [MeasurableSpace CSpace] [MeasurableSpace RSpace] [MeasurableSpace Cut] [MeasurableSingletonClass Cut]
    [MeasurableSpace D] [MeasurableSpace M] [MeasurableSpace Path]
    [MeasurableSpace.CountablyGenerated Cut] [MeasurableSpace.CountablyGenerated D]
    [MeasurableSpace.CountablyGenerated M] (n : ℕ), 1 ≤ n →
    ∀ (A : OneSlabData Ω CSpace RSpace Cut D M Path n), OneSlabInputs A →
    ∀ (Q : Kernel (((Cut × Cut) × D) × M) (((Cut × Cut) × D) × M)) (g h : ℝ),
    OneSlabMove A Q g h → MemLp A.O 2 A.μ ∧
      Integrable (fun z => A.φ z.1) (markedLaw A) ∧
      Integrable (fun z => A.φ z.1) (Q ∘ₘ markedLaw A) ∧
      0 < h ∧ (n : ℝ) * g ^ 2 / h ≤ variance A.O A.μ

/-- Proposition 5.6 (`prop:var-one-slab`): V2 of the printed-time wrapper.
Differs from the frozen version only by `[MeasurableSingletonClass Cut]`.
standard Borel ⇒ measurable singletons; the frozen version is too general: counterexample in W2-N16. -/
def PropVarOneSlabStatementV2 : Prop :=
  ∀ {Ω CSpace RSpace Cut D M Path : Type}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace CSpace] [StandardBorelSpace CSpace]
    [MeasurableSpace RSpace] [StandardBorelSpace RSpace]
    [MeasurableSpace Cut] [MeasurableSingletonClass Cut] [StandardBorelSpace Cut] [MeasurableSpace D] [StandardBorelSpace D]
    [MeasurableSpace M] [StandardBorelSpace M] [MeasurableSpace Path] [StandardBorelSpace Path]
    (β δ : ℝ), 0 < δ → δ < β →
    ∀ (A : OneSlabData Ω CSpace RSpace Cut D M Path (oneSlabCount β δ)),
    OneSlabInputs A →
    ∀ (Q : Kernel (((Cut × Cut) × D) × M) (((Cut × Cut) × D) × M)) (g h : ℝ),
    OneSlabMove A Q g h → MemLp A.O 2 A.μ ∧
      Integrable (fun z => A.φ z.1) (markedLaw A) ∧
      Integrable (fun z => A.φ z.1) (Q ∘ₘ markedLaw A) ∧
      0 < h ∧ ((oneSlabCount β δ : ℕ) : ℝ) * g ^ 2 / h ≤ variance A.O A.μ

/-- N16, Proposition 5.6 (`prop:var-one-slab`): the repaired node alias.
Differs only by the cut-singleton binder in its expanded statement:
standard Borel ⇒ measurable singletons; the frozen version is too general: counterexample in W2-N16. -/
def NodeMarkedDisintegrationStatementV2 : Prop := MarkedDisintegrationStatementV2

/-- N17, Proposition 5.6 (`prop:var-one-slab`): propagate the repaired N16 dependency.
Only the cut-singleton binders and the corresponding V2 dependency/output names change:
standard Borel ⇒ measurable singletons; the frozen version is too general: counterexample in W2-N16. -/
def NodeOneSlabComparisonStatementV2 : Prop :=
  LemVarFibersCoreStatement → GeneralGainStatement → PieceHcrStatement →
    NodeMarkedDisintegrationStatementV2 → OneSlabComparisonStatementV2

/-- N18, Proposition 5.6 (`eq:var-one-slab`): propagate the repaired N16/N17 dependencies.
Only the cut-singleton binders and the corresponding V2 dependency/output names change:
standard Borel ⇒ measurable singletons; the frozen version is too general: counterexample in W2-N16. -/
def NodeOneSlabStatementV2 : Prop :=
  TotalVarianceStatement → NodeMarkedDisintegrationStatementV2 → OneSlabComparisonStatementV2 →
    PropVarOneSlabCoreStatementV2

end SFLean.Variance
