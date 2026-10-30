module

public import SFLean.Statements.Variance.Defs

@[expose] public section

/-!
# Completion interfaces for Chapters 6, 7, 9 and 10
Sources: `06-surgery.tex:255,630–642`, `09-proof-stiffness.tex:22`, `10-proof-ncri.tex:212`.
These are derived interfaces, not additional numbered paper results.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SFLean.Variance

/-- Chapters 6–10 completion glue (`def:var-completion`): averaging commutes with completion.
Reading: the parameter law is independent of the state and is averaged out. -/
def CompletionMixtureStatement : Prop :=
  ∀ {X G : Type} [MeasurableSpace X] [MeasurableSpace G]
    (p : Measure G) [IsProbabilityMeasure p] (q : Kernel (G × X) X) [IsFiniteKernel q],
    (∀ z, q z Set.univ ≤ 1) →
    let completed : Kernel (G × X) X :=
      q + Kernel.withDensity (Kernel.deterministic Prod.snd measurable_snd)
        (fun z _ => 1 - q z Set.univ)
    IsSubProbKernel (mixture p q) ∧ mixture p completed = completion (mixture p q)

/-- Theorem 7.14 and Chapters 9–10 (`thm:surgery`): domination of accepted moves transfers
absolute continuity and absolute convergence to the dominated accepted kernels.
Reading: factor `m` is a positive natural count, with all laws explicitly named. -/
def AcceptedKernelTransferStatement : Prop :=
  ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (q qa : Kernel X X), IsSubProbKernel q → IsSubProbKernel qa →
    ∀ m : ℕ, 1 ≤ m → (∀ x s, qa x s ≤ (m : ℝ≥0∞) * q x s) →
    completion q ∘ₘ μ ≪ μ →
    q ∘ₘ μ ≪ μ ∧ qa ∘ₘ μ ≪ μ ∧ completion qa ∘ₘ μ ≪ μ ∧
    ∀ f : X × X → ℝ, Integrable f (μ ⊗ₘ q) → Integrable f (μ ⊗ₘ qa)

end SFLean.Variance
