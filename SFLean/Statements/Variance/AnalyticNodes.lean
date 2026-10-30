module

public import SFLean.Statements.Variance.Hcr
public import SFLean.Statements.Variance.Fibers
public import SFLean.Statements.Variance.Mixture
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

/-! Analytic content of the proof nodes. `Nodes.lean` records their dependency contracts. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SFLean.Variance

/-- N0a, Definition 5.1 (`def:var-completion`): completion, finiteness and measure identity. -/
def KernelBasicsStatement : Prop :=
  DefVarCompletionStatement ∧
  ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) (q : Kernel X X),
    IsSubProbKernel q → IsFiniteKernel q ∧
    completion q ∘ₘ μ = q ∘ₘ μ + μ.withDensity (fun x => 1 - outMass q x)

/-- N0b, Section 5.1 (`sec:var-hcr`): compute divergence from any measurable density. -/
def DensityFormulaStatement : Prop :=
  ∀ {X : Type} [MeasurableSpace X] (ν μ : Measure X) [SigmaFinite μ]
    (L : X → ℝ≥0∞), Measurable L → ν = μ.withDensity L →
    chiSq ν μ = ∫⁻ x, ENNReal.ofReal (((L x).toReal - 1) ^ 2) ∂μ

/-- N0c, Section 5.1 (`sec:var-hcr`): finite divergence, L², second moment and real integral. -/
def ChiSquareApiStatement : Prop :=
  (∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ],
    chiSq μ μ = 0) ∧
  (∀ {X : Type} [MeasurableSpace X] (ν μ : Measure X), ¬ν ≪ μ → chiSq ν μ = ∞) ∧
  ∀ {X : Type} [MeasurableSpace X] (ν μ : Measure X) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] (L : X → ℝ≥0∞), Measurable L → ν = μ.withDensity L →
    (∀ᵐ x ∂μ, L x < ∞) ∧
    (chiSq ν μ < ∞ ↔ MemLp (fun x => (L x).toReal) 2 μ) ∧
    1 + chiSq ν μ = ∫⁻ x, L x ^ 2 ∂μ ∧
    (chiSq ν μ < ∞ →
      Integrable (fun x => ((L x).toReal - 1) ^ 2) μ ∧
      (chiSq ν μ).toReal = ∫ x, ((L x).toReal - 1) ^ 2 ∂μ)

/-- N0d, Lemma 5.2 (`eq:var-gain`): Bochner integration through a kernel composition. -/
def IntegralCompStatement : Prop :=
  ∀ {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SigmaFinite μ] (κ : Kernel X Y) [IsSFiniteKernel κ] (f : Y → ℝ),
    Integrable f (κ ∘ₘ μ) →
    (∀ᵐ x ∂μ, Integrable f (κ x)) ∧
    Integrable (fun x => ∫ y, f y ∂(κ x)) μ ∧
    (∫ y, f y ∂(κ ∘ₘ μ)) = ∫ x, ∫ y, f y ∂(κ x) ∂μ

/-- N1, Lemma 5.2 proof (`lem:var-hcr`): squared Cauchy–Schwarz with integrability. -/
def CauchySchwarzStatement : Prop :=
  ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) (f g : X → ℝ),
    MemLp f 2 μ → MemLp g 2 μ →
    Integrable (fun x => f x * g x) μ ∧
    Integrable (fun x => f x ^ 2) μ ∧ Integrable (fun x => g x ^ 2) μ ∧
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ

/-- N3, Lemma 5.2 (`eq:var-gain`): general-kernel centered identity. -/
def GeneralGainStatement : Prop :=
  ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (Q : Kernel X X) [IsMarkovKernel Q] (O : X → ℝ), Q ∘ₘ μ ≪ μ →
    MemLp O 2 μ → MemLp (fun x => ((Q ∘ₘ μ).rnDeriv μ x).toReal) 2 μ →
    GainIdentityHolds μ Q O

/-- N3, Lemma 5.2 (`eq:var-gain`): gain equals accepted increment for a completion. -/
def CompletionGainStatement : Prop :=
  ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (q : Kernel X X), IsSubProbKernel q → q ∘ₘ μ ≪ μ →
    ∀ O : X → ℝ, MemLp O 2 μ →
    MemLp (fun x => ((completion q ∘ₘ μ).rnDeriv μ x).toReal) 2 μ → AcceptedGainHolds μ q O

/-- N0e, Lemma 5.3 (`lem:var-mixture`): the mixture has the displayed setwise formula. -/
def MixtureApplyStatement : Prop :=
  ∀ {X G : Type} [MeasurableSpace X] [MeasurableSpace G]
    (p : Measure G) [IsProbabilityMeasure p] (Q : Kernel (G × X) X) [IsSFiniteKernel Q]
    (x : X) (s : Set X), MeasurableSet s → mixture p Q x s = ∫⁻ a, Q (a, x) s ∂p

/-- N7a, Lemma 5.4 proof (`lem:var-fibers`): rectangle identity before conull-set extraction. -/
def FiberRectangleStatement : Prop :=
  ∀ {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (Φ : X → Y), Measurable Φ →
    ∀ (κ : Kernel Y X) [IsMarkovKernel κ], DisintegrationHolds μ Φ κ →
    ∀ (Q : Kernel X X) [IsMarkovKernel Q], Preserves μ Φ Q →
    ∀ L : X → ℝ≥0∞, Measurable L → Q ∘ₘ μ = μ.withDensity L →
    ∀ (A : Set Y) (B : Set X), MeasurableSet A → MeasurableSet B →
    (∫⁻ y in A, (∫⁻ x in B, L x ∂(κ y)) ∂(μ.map Φ)) =
      (μ.map Φ ⊗ₘ (Q ∘ₖ κ)) (A ×ˢ B)

/-- N7b, Lemma 5.4 proof (`lem:var-fibers`): a single conull set of normalized fibre densities. -/
def FiberConullStatement : Prop :=
  ∀ {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated X] (μ : Measure X) [IsProbabilityMeasure μ]
    (Φ : X → Y), Measurable Φ → ∀ (κ : Kernel Y X) [IsMarkovKernel κ],
    DisintegrationHolds μ Φ κ → ∀ (Q : Kernel X X) [IsMarkovKernel Q],
    Preserves μ Φ Q → ∀ L : X → ℝ≥0∞, Measurable L →
    Q ∘ₘ μ = μ.withDensity L → FiberDensityHolds μ Φ κ Q L

end SFLean.Variance
