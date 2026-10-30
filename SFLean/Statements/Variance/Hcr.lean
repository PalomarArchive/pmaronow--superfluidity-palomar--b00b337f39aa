module

public import SFLean.Statements.Variance.Defs
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.Moments.Variance

@[expose] public section

/-! Chapter 5, Lemma 5.2 (`lem:var-hcr`), `04-variance.tex:23–40`.
General measurable-space cores are separated from the paper's standard-Borel wrapper. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SFLean.Variance
variable {X : Type} [MeasurableSpace X]

/-- Lemma 5.2(1) (`eq:var-likelihood`): density and divergence of the completion. -/
def LikelihoodHolds (μ : Measure X) (q : Kernel X X) : Prop :=
  completion q ∘ₘ μ ≪ μ ∧
  (completion q ∘ₘ μ).rnDeriv μ =ᵐ[μ]
    (fun x => 1 - outMass q x + inDensity q μ x) ∧
  chiSq (completion q ∘ₘ μ) μ =
    ∫⁻ x, ENNReal.ofReal (((inDensity q μ x).toReal - (outMass q x).toReal) ^ 2) ∂μ

/-- Lemma 5.2(2) (`eq:var-gain`): absolute convergence and centered gain identity. -/
def GainIdentityHolds (μ : Measure X) (Q : Kernel X X) (O : X → ℝ) : Prop :=
  Integrable O μ ∧ Integrable O (Q ∘ₘ μ) ∧
  Integrable (fun x => (O x - ∫ y, O y ∂μ) * (((Q ∘ₘ μ).rnDeriv μ x).toReal - 1)) μ ∧
  meanGain μ Q O =
    ∫ x, (O x - ∫ y, O y ∂μ) * (((Q ∘ₘ μ).rnDeriv μ x).toReal - 1) ∂μ

/-- Lemma 5.2(2) (`eq:var-gain`): accepted moves alone compute the gain.
Reading: absolute convergence of the double integral means integrability for the joint law. -/
def AcceptedGainHolds (μ : Measure X) (q : Kernel X X) (O : X → ℝ) : Prop :=
  Integrable (fun z : X × X => O z.2 - O z.1) (μ ⊗ₘ q) ∧
  meanGain μ (completion q) O = ∫ z, (O z.2 - O z.1) ∂(μ ⊗ₘ q)

/-- Lemma 5.2(2) (`eq:var-hcr`): HCR and its zero-divergence consequence.
Finiteness is explicit before converting the divergence to a real number. -/
def HcrHolds (μ : Measure X) (Q : Kernel X X) (O : X → ℝ) : Prop :=
  chiSq (Q ∘ₘ μ) μ < ∞ ∧
  (meanGain μ Q O) ^ 2 ≤ variance O μ * (chiSq (Q ∘ₘ μ) μ).toReal ∧
  (chiSq (Q ∘ₘ μ) μ = 0 → meanGain μ Q O = 0)

/-- Lemma 5.2(1) (`lem:var-hcr`), generalized to measurable spaces. -/
def LemVarHcrPart1CoreStatement : Prop :=
  ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (q : Kernel X X), IsSubProbKernel q → q ∘ₘ μ ≪ μ → LikelihoodHolds μ q

/-- Lemma 5.2(2) (`lem:var-hcr`), for a general probability kernel. -/
def GeneralHcrStatement : Prop :=
  ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (Q : Kernel X X) [IsMarkovKernel Q] (O : X → ℝ), Q ∘ₘ μ ≪ μ →
    MemLp O 2 μ → MemLp (fun x => ((Q ∘ₘ μ).rnDeriv μ x).toReal) 2 μ →
    GainIdentityHolds μ Q O ∧ HcrHolds μ Q O

/-- Lemma 5.2 (`lem:var-hcr`), both parts as printed, with standing standard-Borel hypothesis. -/
def LemVarHcrStatement : Prop :=
  ∀ {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (q : Kernel X X),
    IsSubProbKernel q → q ∘ₘ μ ≪ μ →
    LikelihoodHolds μ q ∧ ∀ O : X → ℝ, MemLp O 2 μ →
      MemLp (fun x => ((completion q ∘ₘ μ).rnDeriv μ x).toReal) 2 μ →
      GainIdentityHolds μ (completion q) O ∧ AcceptedGainHolds μ q O ∧
      HcrHolds μ (completion q) O

end SFLean.Variance
