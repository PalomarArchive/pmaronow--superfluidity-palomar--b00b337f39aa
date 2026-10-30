module

public import SFLean.Statements.Variance.OneSlab
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

/-! Sharp two-point model proposed in L2 viability §6. The proof is node N20. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SFLean.Variance

/-- N20, checking Lemma 5.2 (`lem:var-hcr`): uniform two-point law. -/
def boolLaw : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

/-- N20, checking Definition 5.1 (`def:var-completion`): half of a move from false to true. -/
def boolAccepted : Kernel Bool Bool :=
  Kernel.piecewise (s := {false}) (MeasurableSet.singleton false)
    (Kernel.const Bool ((1 / 2 : ℝ≥0∞) • Measure.dirac true)) 0

/-- N20, checking Lemma 5.2 (`lem:var-hcr`): indicator of the true state. -/
def boolObservable (b : Bool) : ℝ := if b then 1 else 0

/-- N20, checking Proposition 5.6 (`prop:var-one-slab`): sum of independent indicators. -/
def boolCount (n : ℕ) (x : Fin n → Bool) : ℝ := ∑ j, boolObservable (x j)

/-- N20: sharp HCR and sharp one-slab lower bound with genuinely nonzero gain.
Reading: the existence assertion includes all imported slab facts and move hypotheses. -/
def SharpBoolModelStatement : Prop :=
  IsProbabilityMeasure boolLaw ∧ IsSubProbKernel boolAccepted ∧
  completion boolAccepted ∘ₘ boolLaw ≪ boolLaw ∧
  MemLp boolObservable 2 boolLaw ∧
  MemLp (fun b => ((completion boolAccepted ∘ₘ boolLaw).rnDeriv boolLaw b).toReal) 2 boolLaw ∧
  Integrable boolObservable (completion boolAccepted ∘ₘ boolLaw) ∧
  chiSq (completion boolAccepted ∘ₘ boolLaw) boolLaw = 1 / 4 ∧
  meanGain boolLaw (completion boolAccepted) boolObservable = 1 / 4 ∧
  variance boolObservable boolLaw = 1 / 4 ∧
  ∀ n : ℕ, 1 ≤ n →
    ∃ A : OneSlabData (Fin n → Bool) Unit Unit Unit Bool Unit (Fin n → Bool) n,
    ∃ Q : Kernel (((Unit × Unit) × Bool) × Unit) (((Unit × Unit) × Bool) × Unit),
    A.Pbar = Measure.pi (fun _ : Fin n => boolLaw) ∧ A.μ = A.Pbar ∧ A.Cat = id ∧
    A.φ = (fun z => boolObservable z.2) ∧ A.O = boolCount n ∧
    A.νδ = Kernel.const (Unit × Unit) boolLaw ∧
    A.marking = Kernel.const ((Unit × Unit) × Bool) (Measure.dirac ()) ∧
    OneSlabInputs A ∧ OneSlabMove A Q (1 / 4) (1 / 4) ∧
    chiSq (Q ∘ₘ markedLaw A) (markedLaw A) = 1 / 4 ∧
    meanGain (markedLaw A) Q (fun z => A.φ z.1) = 1 / 4 ∧
    MemLp A.O 2 A.μ ∧ variance A.O A.μ = (n : ℝ) / 4 ∧
    (n : ℝ) * (1 / 4 : ℝ) ^ 2 / (1 / 4 : ℝ) = variance A.O A.μ

end SFLean.Variance
