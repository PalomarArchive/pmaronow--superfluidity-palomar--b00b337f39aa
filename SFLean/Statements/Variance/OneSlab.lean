module

public import SFLean.Statements.Variance.Slabs
public import SFLean.Statements.Variance.Fibers
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

/-!
# Abstract data for Proposition 5.6
Source: `04-variance.tex:159–192` (`prop:var-one-slab`).
Reading: Bose slab construction and the vector observables are supplied by Chapter 3;
this target proves the abstract probabilistic deduction for their scalar contributions.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SFLean.Variance

/-- Proposition 5.6 (`prop:var-one-slab`): complete-slab count, used with `0 < δ < β`. -/
def oneSlabCount (β δ : ℝ) : ℕ := ⌊β / δ⌋₊

/-- Proposition 5.6 (`prop:var-one-slab`): unmarked concatenation and one-slab data.
No probabilistic or geometric properties are stored as proof fields. -/
structure OneSlabData (Ω CSpace RSpace Cut D M Path : Type) [MeasurableSpace Ω]
    [MeasurableSpace CSpace] [MeasurableSpace RSpace] [MeasurableSpace Cut]
    [MeasurableSpace D] [MeasurableSpace M] [MeasurableSpace Path] (n : ℕ) where
  /-- Proposition 3.17 (`prop:id-slabs`): the marked decomposition law, before extra marks. -/
  Pbar : Measure Ω
  /-- Proposition 3.17 (`prop:id-slabs`): all cuts. -/
  C : Ω → CSpace
  /-- Proposition 3.17 (`prop:id-slabs`): data of every full slab. -/
  Dj : Fin n → Ω → D
  /-- Proposition 3.17 (`prop:id-slabs`): remainder data. -/
  R : Ω → RSpace
  /-- Proposition 3.17 (`prop:id-slabs`): the two cuts adjacent to each full slab. -/
  cutPair : Fin n → CSpace → Cut × Cut
  /-- Proposition 3.17(2) (`eq:id-slab-law`): conditional one-slab law. -/
  νδ : Kernel (Cut × Cut) D
  /-- Proposition 3.17(4) (`eq:id-slab-marginal`): unmarked one-slab marginal. -/
  μδ : Measure ((Cut × Cut) × D)
  /-- Proposition 3.17(3) (`prop:id-slabs`): Bose path law. -/
  μ : Measure Path
  /-- Proposition 3.17(3) (`prop:id-slabs`): concatenation. -/
  Cat : Ω → Path
  /-- Proposition 5.6 (`prop:var-one-slab`): scalar winding or area contribution. -/
  φ : (Cut × Cut) × D → ℝ
  /-- Proposition 5.6 (`prop:var-one-slab`): scalar total winding or area. -/
  O : Path → ℝ
  /-- Proposition 3.17(5) (`eq:id-additivity`): remainder contribution. -/
  OR : CSpace × RSpace → ℝ
  /-- Proposition 5.6 (`prop:var-one-slab`): the additional marking kernel. -/
  marking : Kernel ((Cut × Cut) × D) M

variable {Ω CSpace RSpace Cut D M Path : Type} [MeasurableSpace Ω]
  [MeasurableSpace CSpace] [MeasurableSpace RSpace] [MeasurableSpace Cut]
  [MeasurableSpace D] [MeasurableSpace M] [MeasurableSpace Path] {n : ℕ}

/-- Proposition 5.6 (`prop:var-one-slab`): named marked one-slab law. -/
def markedLaw (A : OneSlabData Ω CSpace RSpace Cut D M Path n) :
    Measure (((Cut × Cut) × D) × M) := A.μδ ⊗ₘ A.marking

/-- Proposition 5.6 (`prop:var-one-slab`): cuts of a marked one-slab variable. -/
def cutsOf (z : ((Cut × Cut) × D) × M) : Cut × Cut := z.1.1

/-- Proposition 5.6 (`prop:var-one-slab`): elementary measurability and normalization inputs. -/
def OneSlabRegular (A : OneSlabData Ω CSpace RSpace Cut D M Path n) : Prop :=
  IsProbabilityMeasure A.Pbar ∧ IsProbabilityMeasure A.μδ ∧ IsProbabilityMeasure A.μ ∧
  IsMarkovKernel A.νδ ∧ IsMarkovKernel A.marking ∧ Measurable A.C ∧
  (∀ j, Measurable (A.Dj j)) ∧ Measurable A.R ∧
  (∀ j, Measurable (A.cutPair j)) ∧ Measurable A.Cat ∧ Measurable A.φ ∧
  Measurable A.O ∧ Measurable A.OR

/-- Proposition 3.17(2) (`prop:id-slabs`): conditional laws and pairwise consequences of independence.
Reading: `comap` is written with an explicit measurable witness passed separately. -/
def IdSlabsPart2Holds (A : OneSlabData Ω CSpace RSpace Cut D M Path n)
    (hc : ∀ j, Measurable (A.cutPair j)) : Prop :=
  (∀ j, A.Pbar.map (fun ω => (A.C ω, A.Dj j ω)) =
    A.Pbar.map A.C ⊗ₘ A.νδ.comap (A.cutPair j) (hc j)) ∧
  (∀ j k, j ≠ k → A.Pbar.map (fun ω => ((A.C ω, A.Dj k ω), A.Dj j ω)) =
    A.Pbar.map (fun ω => (A.C ω, A.Dj k ω)) ⊗ₘ
      (A.νδ.comap (A.cutPair j) (hc j)).prodMkRight D) ∧
  (∀ j, A.Pbar.map (fun ω => ((A.C ω, A.R ω), A.Dj j ω)) =
    A.Pbar.map (fun ω => (A.C ω, A.R ω)) ⊗ₘ
      (A.νδ.comap (A.cutPair j) (hc j)).prodMkRight RSpace)

/-- Proposition 3.17(3) (`prop:id-slabs`): concatenation has exactly the Bose path law. -/
def IdSlabsPart3Holds (A : OneSlabData Ω CSpace RSpace Cut D M Path n) : Prop :=
  A.Pbar.map A.Cat = A.μ

/-- Proposition 3.17(4) (`eq:id-slab-marginal`): every full slab has the same marginal. -/
def IdSlabsPart4Holds (A : OneSlabData Ω CSpace RSpace Cut D M Path n) : Prop :=
  ∀ j, A.Pbar.map (fun ω => (A.cutPair j (A.C ω), A.Dj j ω)) = A.μδ

/-- Proposition 3.17(5) (`eq:id-additivity`): scalar additivity and finite second moments. -/
def IdSlabsPart5Holds (A : OneSlabData Ω CSpace RSpace Cut D M Path n) : Prop :=
  (∀ᵐ ω ∂A.Pbar, A.O (A.Cat ω) =
    (∑ j, A.φ (A.cutPair j (A.C ω), A.Dj j ω)) + A.OR (A.C ω, A.R ω)) ∧
  (∀ j, MemLp (fun ω => A.φ (A.cutPair j (A.C ω), A.Dj j ω)) 2 A.Pbar) ∧
  MemLp (fun ω => A.OR (A.C ω, A.R ω)) 2 A.Pbar

/-- Proposition 5.6 (`prop:var-one-slab`): the exact hypotheses consumed from Chapter 3. -/
def OneSlabInputs (A : OneSlabData Ω CSpace RSpace Cut D M Path n) : Prop :=
  OneSlabRegular A ∧ ∃ hc : ∀ j, Measurable (A.cutPair j),
    IdSlabsPart2Holds A hc ∧ IdSlabsPart3Holds A ∧ IdSlabsPart4Holds A ∧ IdSlabsPart5Holds A

/-- Proposition 5.6 (`prop:var-one-slab`): accepted move hypotheses on the marked one-slab law.
Reading: `h : ℝ` is finite; positivity, when needed, follows from positive gain and HCR. -/
def OneSlabMove (A : OneSlabData Ω CSpace RSpace Cut D M Path n)
    (Q : Kernel (((Cut × Cut) × D) × M) (((Cut × Cut) × D) × M)) (g h : ℝ) : Prop :=
  IsMarkovKernel Q ∧ Preserves (markedLaw A) cutsOf Q ∧
  Q ∘ₘ markedLaw A ≪ markedLaw A ∧ 0 < g ∧
  g ≤ meanGain (markedLaw A) Q (fun z => A.φ z.1) ∧
  chiSq (Q ∘ₘ markedLaw A) (markedLaw A) ≤ ENNReal.ofReal h

/-- Proposition 5.6 (`eq:var-one-slab`), generalized core with any positive slab count. -/
def PropVarOneSlabCoreStatement : Prop :=
  ∀ {Ω CSpace RSpace Cut D M Path : Type} [MeasurableSpace Ω]
    [MeasurableSpace CSpace] [MeasurableSpace RSpace] [MeasurableSpace Cut]
    [MeasurableSpace D] [MeasurableSpace M] [MeasurableSpace Path]
    [MeasurableSpace.CountablyGenerated Cut] [MeasurableSpace.CountablyGenerated D]
    [MeasurableSpace.CountablyGenerated M] (n : ℕ), 1 ≤ n →
    ∀ (A : OneSlabData Ω CSpace RSpace Cut D M Path n), OneSlabInputs A →
    ∀ (Q : Kernel (((Cut × Cut) × D) × M) (((Cut × Cut) × D) × M)) (g h : ℝ),
    OneSlabMove A Q g h → MemLp A.O 2 A.μ ∧
      Integrable (fun z => A.φ z.1) (markedLaw A) ∧
      Integrable (fun z => A.φ z.1) (Q ∘ₘ markedLaw A) ∧
      0 < h ∧ (n : ℝ) * g ^ 2 / h ≤ variance A.O A.μ

/-- Proposition 5.6 (`prop:var-one-slab`), abstract version with printed time range and count.
Reading: winding/area definitions and Chapter 3 facts are explicit inputs; all relevant spaces
are standard Borel. The lower bound includes square integrability to exclude undefined variance. -/
def PropVarOneSlabStatement : Prop :=
  ∀ {Ω CSpace RSpace Cut D M Path : Type}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace CSpace] [StandardBorelSpace CSpace]
    [MeasurableSpace RSpace] [StandardBorelSpace RSpace]
    [MeasurableSpace Cut] [StandardBorelSpace Cut] [MeasurableSpace D] [StandardBorelSpace D]
    [MeasurableSpace M] [StandardBorelSpace M] [MeasurableSpace Path] [StandardBorelSpace Path]
    (β δ : ℝ), 0 < δ → δ < β →
    ∀ (A : OneSlabData Ω CSpace RSpace Cut D M Path (oneSlabCount β δ)),
    OneSlabInputs A →
    ∀ (Q : Kernel (((Cut × Cut) × D) × M) (((Cut × Cut) × D) × M)) (g h : ℝ),
    OneSlabMove A Q g h → MemLp A.O 2 A.μ ∧
      Integrable (fun z => A.φ z.1) (markedLaw A) ∧
      Integrable (fun z => A.φ z.1) (Q ∘ₘ markedLaw A) ∧
      0 < h ∧ ((oneSlabCount β δ : ℕ) : ℝ) * g ^ 2 / h ≤ variance A.O A.μ

end SFLean.Variance
