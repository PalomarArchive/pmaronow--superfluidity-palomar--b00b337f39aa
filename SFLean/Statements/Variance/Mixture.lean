module

public import SFLean.Statements.Variance.Defs
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

/-! Lemma 5.3 (`lem:var-mixture`), `04-variance.tex:62–72`. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SFLean.Variance
variable {X G : Type} [MeasurableSpace X] [MeasurableSpace G]

/-- Lemma 5.3 (`eq:var-mixture`): density and independent-copy unsigned identity. -/
def MixtureUnsignedHolds (μ : Measure X) (p : Measure G) (Q : Kernel (G × X) X)
    (L : G → X → ℝ≥0∞) : Prop :=
  mixture p Q ∘ₘ μ ≪ μ ∧
  mixture p Q ∘ₘ μ = μ.withDensity (fun x => ∫⁻ a, L a x ∂p) ∧
  1 + chiSq (mixture p Q ∘ₘ μ) μ =
    ∫⁻ a, ∫⁻ b, ∫⁻ x, L a x * L b x ∂μ ∂p ∂p

/-- Lemma 5.3 (`eq:var-mixture-signed`): integrable signed independent-copy identity.
Reading: inner integrals exist for almost every parameter pair. -/
def MixtureSignedHolds (μ : Measure X) (p : Measure G) (Q : Kernel (G × X) X)
    (L : G → X → ℝ≥0∞) : Prop :=
  chiSq (mixture p Q ∘ₘ μ) μ < ∞ ∧
  (∀ᵐ z : G × G ∂(p.prod p),
    Integrable (fun x => ((L z.1 x).toReal - 1) * ((L z.2 x).toReal - 1)) μ) ∧
  Integrable (fun z : G × G =>
    ∫ x, ((L z.1 x).toReal - 1) * ((L z.2 x).toReal - 1) ∂μ) (p.prod p) ∧
  (chiSq (mixture p Q ∘ₘ μ) μ).toReal =
    ∫ z, ∫ x, ((L z.1 x).toReal - 1) * ((L z.2 x).toReal - 1) ∂μ ∂(p.prod p)

/-- Lemma 5.3 (`lem:var-mixture`), unsigned generalized core. -/
def LemVarMixtureUnsignedCoreStatement : Prop :=
  ∀ {X G : Type} [MeasurableSpace X] [MeasurableSpace G]
    (μ : Measure X) [IsProbabilityMeasure μ] (p : Measure G) [IsProbabilityMeasure p]
    (Q : Kernel (G × X) X) [IsMarkovKernel Q] (L : G → X → ℝ≥0∞),
    Measurable (Function.uncurry L) →
    (∀ᵐ a ∂p, Q.sectR a ∘ₘ μ = μ.withDensity (L a)) → MixtureUnsignedHolds μ p Q L

/-- Lemma 5.3 (`lem:var-mixture`), signed generalized core. -/
def LemVarMixtureSignedCoreStatement : Prop :=
  ∀ {X G : Type} [MeasurableSpace X] [MeasurableSpace G]
    (μ : Measure X) [IsProbabilityMeasure μ] (p : Measure G) [IsProbabilityMeasure p]
    (Q : Kernel (G × X) X) [IsMarkovKernel Q] (L : G → X → ℝ≥0∞),
    Measurable (Function.uncurry L) →
    (∀ᵐ a ∂p, Q.sectR a ∘ₘ μ = μ.withDensity (L a)) →
    (∫⁻ a, ∫⁻ x, L a x ^ 2 ∂μ ∂p) < ∞ → MixtureSignedHolds μ p Q L

/-- Lemma 5.3 (`lem:var-mixture`), as printed on standard Borel spaces. -/
def LemVarMixtureStatement : Prop :=
  ∀ {X G : Type} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace G] [StandardBorelSpace G]
    (μ : Measure X) [IsProbabilityMeasure μ] (p : Measure G) [IsProbabilityMeasure p]
    (Q : Kernel (G × X) X) [IsMarkovKernel Q] (L : G → X → ℝ≥0∞),
    Measurable (Function.uncurry L) →
    (∀ᵐ a ∂p, Q.sectR a ∘ₘ μ = μ.withDensity (L a)) →
    MixtureUnsignedHolds μ p Q L ∧
    ((∫⁻ a, ∫⁻ x, L a x ^ 2 ∂μ ∂p) < ∞ → MixtureSignedHolds μ p Q L)

end SFLean.Variance
