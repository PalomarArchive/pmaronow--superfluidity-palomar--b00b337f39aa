module

public import SFLean.Statements.Variance.Defs
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

/-! Lemma 5.4 (`lem:var-fibers`), `04-variance.tex:94–114`.
The gluing variant is the converse used in `06-surgery.tex:630–638`. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SFLean.Variance
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- Lemma 5.4 (`lem:var-fibers`): disintegration with concentration on fibres. -/
def DisintegrationHolds (μ : Measure X) (Φ : X → Y) (κ : Kernel Y X) : Prop :=
  (∀ᵐ y ∂(μ.map Φ), ∀ᵐ x ∂(κ y), Φ x = y) ∧ κ ∘ₘ μ.map Φ = μ

/-- Lemma 5.4 (`lem:var-fibers`): the move preserves the exposed coordinate almost surely. -/
def Preserves (μ : Measure X) (Φ : X → Y) (Q : Kernel X X) : Prop :=
  ∀ᵐ x ∂μ, ∀ᵐ x' ∂(Q x), Φ x' = Φ x

/-- Lemma 5.4 (`lem:var-fibers`): one conull set on which the fibre density is normalized. -/
def FiberDensityHolds (μ : Measure X) (Φ : X → Y) (κ : Kernel Y X)
    (Q : Kernel X X) (L : X → ℝ≥0∞) : Prop :=
  ∀ᵐ y ∂(μ.map Φ), Q ∘ₘ κ y = (κ y).withDensity L ∧ ∫⁻ x, L x ∂(κ y) = 1

/-- Lemma 5.4 (`eq:var-fibers`): divergence disintegrates along the preserved coordinate. -/
def FiberDivergenceHolds (μ : Measure X) (Φ : X → Y) (κ : Kernel Y X)
    (Q : Kernel X X) : Prop :=
  chiSq (Q ∘ₘ μ) μ = ∫⁻ y, chiSq (Q ∘ₘ κ y) (κ y) ∂(μ.map Φ)

/-- Lemma 5.4 (`lem:var-fibers`), generalized countably generated core. -/
def LemVarFibersCoreStatement : Prop :=
  ∀ {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated X] (μ : Measure X) [IsProbabilityMeasure μ]
    (Φ : X → Y), Measurable Φ → ∀ (κ : Kernel Y X) [IsMarkovKernel κ],
    DisintegrationHolds μ Φ κ → ∀ (Q : Kernel X X) [IsMarkovKernel Q],
    Preserves μ Φ Q → ∀ L : X → ℝ≥0∞, Measurable L →
    Q ∘ₘ μ = μ.withDensity L →
    FiberDensityHolds μ Φ κ Q L ∧ FiberDivergenceHolds μ Φ κ Q

/-- Lemma 5.4 (`lem:var-fibers`), as printed with literal fibre concentration. -/
def LemVarFibersStatement : Prop :=
  ∀ {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (Φ : X → Y), Measurable Φ →
    ∀ (κ : Kernel Y X) [IsMarkovKernel κ],
    (∀ᵐ y ∂(μ.map Φ), κ y (Φ ⁻¹' {y}) = 1) → κ ∘ₘ μ.map Φ = μ →
    ∀ (Q : Kernel X X) [IsMarkovKernel Q], Preserves μ Φ Q →
    ∀ L : X → ℝ≥0∞, Measurable L → Q ∘ₘ μ = μ.withDensity L →
    FiberDensityHolds μ Φ κ Q L ∧ FiberDivergenceHolds μ Φ κ Q

/-- Lemma 5.4′, gluing used in Theorem 7.14 Step 7 (`thm:surgery`).
Reading: the jointly measurable fibre density is evaluated at `(Φ x,x)` globally. -/
def LemVarFibersGluingStatement : Prop :=
  ∀ {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (Φ : X → Y), Measurable Φ →
    ∀ (κ : Kernel Y X) [IsMarkovKernel κ], DisintegrationHolds μ Φ κ →
    ∀ (Q : Kernel X X) [IsMarkovKernel Q] (L : Y → X → ℝ≥0∞),
    Measurable (Function.uncurry L) →
    (∀ᵐ y ∂(μ.map Φ), Q ∘ₘ κ y = (κ y).withDensity (L y)) →
    Q ∘ₘ μ = μ.withDensity (fun x => L (Φ x) x) ∧ Q ∘ₘ μ ≪ μ ∧
    chiSq (Q ∘ₘ μ) μ =
      ∫⁻ y, ∫⁻ x, ENNReal.ofReal (((L y x).toReal - 1) ^ 2) ∂(κ y) ∂(μ.map Φ)

end SFLean.Variance
