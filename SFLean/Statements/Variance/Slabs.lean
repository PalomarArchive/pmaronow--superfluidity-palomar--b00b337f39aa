module

public import SFLean.Statements.Variance.Hcr
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.CondVar

@[expose] public section

/-!
# Lemma 5.5: conditionally independent pieces
Source: `04-variance.tex:122–157` (`lem:var-slabs`).
Reading: joint measurability of the contributions is explicit. Kernel-form cores use only
pairwise conditional independence; the printed wrapper retains mutual independence.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SFLean.Variance

/-- Lemma 5.5 (`lem:var-slabs`): data of the pieces, their conditional laws and observables.
All properties of these data are separate predicates. Indices `Fin m` represent printed `1,…,m`. -/
structure SlabData (Ω CSpace RSpace : Type) [MeasurableSpace Ω] [MeasurableSpace CSpace]
    [MeasurableSpace RSpace] (m : ℕ) (E : Fin m → Type) [∀ j, MeasurableSpace (E j)] where
  /-- Lemma 5.5 (`lem:var-slabs`): the ambient law. -/
  P : Measure Ω
  /-- Lemma 5.5 (`lem:var-slabs`): the conditioned random element. -/
  C : Ω → CSpace
  /-- Lemma 5.5 (`lem:var-slabs`): the pieces. -/
  S : ∀ j, Ω → E j
  /-- Lemma 5.5 (`lem:var-slabs`): the remainder. -/
  R : Ω → RSpace
  /-- Lemma 5.5 (`lem:var-slabs`): regular conditional laws of the pieces given the cuts. -/
  ν : ∀ j, Kernel CSpace (E j)
  /-- Lemma 5.5 (`lem:var-slabs`): contribution of each piece. -/
  O : ∀ j, CSpace × E j → ℝ
  /-- Lemma 5.5 (`lem:var-slabs`): contribution of the remainder. -/
  OR : CSpace × RSpace → ℝ

variable {Ω CSpace RSpace : Type} [MeasurableSpace Ω] [MeasurableSpace CSpace]
  [MeasurableSpace RSpace] {m : ℕ} {E : Fin m → Type} [∀ j, MeasurableSpace (E j)]

/-- Lemma 5.5 (`lem:var-slabs`): probability, measurability and conditional-law identities. -/
def SlabRegular (A : SlabData Ω CSpace RSpace m E) : Prop :=
  IsProbabilityMeasure A.P ∧ Measurable A.C ∧ (∀ j, Measurable (A.S j)) ∧
  Measurable A.R ∧ (∀ j, IsMarkovKernel (A.ν j)) ∧
  (∀ j, A.P.map (fun ω => (A.C ω, A.S j ω)) = A.P.map A.C ⊗ₘ A.ν j) ∧
  (∀ j, Measurable (A.O j)) ∧ Measurable A.OR

/-- Lemma 5.5 (`lem:var-slabs`): the square-integrability assumptions as printed. -/
def SlabL2 (A : SlabData Ω CSpace RSpace m E) : Prop :=
  (∀ j, MemLp (fun ω => A.O j (A.C ω, A.S j ω)) 2 A.P) ∧
  MemLp (fun ω => A.OR (A.C ω, A.R ω)) 2 A.P

/-- Lemma 5.5 (`lem:var-slabs`): pairwise conditional independence in kernel form. -/
def SlabPairwise (A : SlabData Ω CSpace RSpace m E) : Prop :=
  (∀ j k, j ≠ k → A.P.map (fun ω => ((A.C ω, A.S k ω), A.S j ω)) =
    A.P.map (fun ω => (A.C ω, A.S k ω)) ⊗ₘ (A.ν j).prodMkRight (E k)) ∧
  (∀ j, A.P.map (fun ω => ((A.C ω, A.R ω), A.S j ω)) =
    A.P.map (fun ω => (A.C ω, A.R ω)) ⊗ₘ (A.ν j).prodMkRight RSpace)

/-- Lemma 5.5 (`lem:var-slabs`): the observable is the sum of all pieces and remainder. -/
def slabObservable (A : SlabData Ω CSpace RSpace m E) (ω : Ω) : ℝ :=
  (∑ j, A.O j (A.C ω, A.S j ω)) + A.OR (A.C ω, A.R ω)

/-- Lemma 5.5 (`lem:var-slabs`): conditional mean, used under the L² assumptions. -/
def conditionalMean {F : Type} [MeasurableSpace F] (ν : Kernel CSpace F)
    (O : CSpace × F → ℝ) (c : CSpace) : ℝ := ∫ s, O (c, s) ∂(ν c)

/-- Lemma 5.5 (`eq:var-slabs`): expected conditional variance via the given conditional law. -/
def expCondVar {F : Type} [MeasurableSpace F] (ρ : Measure CSpace)
    (ν : Kernel CSpace F) (O : CSpace × F → ℝ) : ℝ :=
  ∫ c, ∫ s, (O (c, s) - conditionalMean ν O c) ^ 2 ∂(ν c) ∂ρ

/-- Lemma 5.5 (`lem:var-slabs`): integrated fibre divergence. -/
def hDiv {F : Type} [MeasurableSpace F] (ρ : Measure CSpace) (ν : Kernel CSpace F)
    (L : CSpace → F → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ c, ∫⁻ s, ENNReal.ofReal (((L c s).toReal - 1) ^ 2) ∂(ν c) ∂ρ

/-- Lemma 5.5 (`lem:var-slabs`): mean gain for a kernel changing one piece. -/
def pieceGain {F : Type} [MeasurableSpace F] (P : Measure Ω) (C : Ω → CSpace)
    (S : Ω → F) (O : CSpace × F → ℝ) (Q : Kernel (CSpace × F) F) : ℝ :=
  ∫ ω, ((∫ s', O (C ω, s') ∂(Q (C ω, S ω))) - O (C ω, S ω)) ∂P

/-- Lemma 5.5 (`lem:var-slabs`): conditional mean-zero residual of a piece. -/
def pieceResidual (A : SlabData Ω CSpace RSpace m E) (j : Fin m) (ω : Ω) : ℝ :=
  A.O j (A.C ω, A.S j ω) - conditionalMean (A.ν j) (A.O j) (A.C ω)

/-- Lemma 5.5 (`lem:var-slabs`): the cut-measurable term plus centered remainder. -/
def residualRemainder (A : SlabData Ω CSpace RSpace m E) (ω : Ω) : ℝ :=
  (∑ j, conditionalMean (A.ν j) (A.O j) (A.C ω)) + A.OR (A.C ω, A.R ω) -
    ∫ ω', slabObservable A ω' ∂A.P

/-- Lemma 5.5 (`lem:var-slabs`): kernels and likelihoods for every piece, as data. -/
structure SlabMoves (A : SlabData Ω CSpace RSpace m E) where
  /-- Lemma 5.5 (`lem:var-slabs`): the jointly measurable piece kernels. -/
  Q : ∀ j, Kernel (CSpace × E j) (E j)
  /-- Lemma 5.5 (`lem:var-slabs`): jointly measurable fibre densities. -/
  L : ∀ j, CSpace → E j → ℝ≥0∞

/-- Lemma 5.5 (`lem:var-slabs`): assumptions on piece moves and finite divergence. -/
def SlabMovesRegular (A : SlabData Ω CSpace RSpace m E) (B : SlabMoves A) : Prop :=
  ∀ j, IsMarkovKernel (B.Q j) ∧ Measurable (Function.uncurry (B.L j)) ∧
    (∀ᵐ c ∂(A.P.map A.C), (B.Q j).sectR c ∘ₘ A.ν j c = (A.ν j c).withDensity (B.L j c)) ∧
    hDiv (A.P.map A.C) (A.ν j) (B.L j) < ∞

/-- Lemma 5.5 (`eq:var-slabs`): both inequalities and well-defined gains.
Reading: the zero-denominator case includes the asserted zero numerator. -/
def SlabsHolds (A : SlabData Ω CSpace RSpace m E) (B : SlabMoves A) : Prop :=
  MemLp (slabObservable A) 2 A.P ∧
  (∀ j, (∀ᵐ ω ∂A.P, Integrable (fun s' => A.O j (A.C ω, s')) (B.Q j (A.C ω, A.S j ω))) ∧
    Integrable (fun ω => (∫ s', A.O j (A.C ω, s') ∂(B.Q j (A.C ω, A.S j ω))) -
      A.O j (A.C ω, A.S j ω)) A.P ∧
    (hDiv (A.P.map A.C) (A.ν j) (B.L j) = 0 →
      pieceGain A.P A.C (A.S j) (A.O j) (B.Q j) = 0)) ∧
  (∑ j, expCondVar (A.P.map A.C) (A.ν j) (A.O j)) ≤ variance (slabObservable A) A.P ∧
  (∑ j, (pieceGain A.P A.C (A.S j) (A.O j) (B.Q j)) ^ 2 /
    (hDiv (A.P.map A.C) (A.ν j) (B.L j)).toReal) ≤
      ∑ j, expCondVar (A.P.map A.C) (A.ν j) (A.O j) ∧
  ∀ g h : ℝ, 0 < g →
    (∀ j, g ≤ pieceGain A.P A.C (A.S j) (A.O j) (B.Q j)) →
    (∀ j, hDiv (A.P.map A.C) (A.ν j) (B.L j) ≤ ENNReal.ofReal h) →
    (m : ℝ) * g ^ 2 / h ≤ variance (slabObservable A) A.P

/-- Lemma 5.5 (`lem:var-slabs`), the kernel-form generalized core. -/
def LemVarSlabsCoreStatement : Prop :=
  ∀ {Ω CSpace RSpace : Type} [MeasurableSpace Ω] [MeasurableSpace CSpace]
    [MeasurableSpace RSpace] {m : ℕ} {E : Fin m → Type} [∀ j, MeasurableSpace (E j)]
    (A : SlabData Ω CSpace RSpace m E),
    SlabRegular A → SlabL2 A → SlabPairwise A → ∀ B : SlabMoves A,
    SlabMovesRegular A B → SlabsHolds A B

/-- Lemma 5.5 (`lem:var-slabs`): dependent measurable structure for the pieces and remainder.
Reading: supplied explicitly to avoid adding a registered typeclass rule. -/
def pieceMeasurable (RSpace : Type) [MeasurableSpace RSpace] (E : Fin m → Type)
    [∀ j, MeasurableSpace (E j)] : (i : Option (Fin m)) → MeasurableSpace (Option.elim i RSpace E)
  | none => (inferInstance : MeasurableSpace RSpace)
  | some j => (inferInstance : MeasurableSpace (E j))

/-- Lemma 5.5 (`lem:var-slabs`): the dependent family consisting of pieces and remainder. -/
def pieceFunctions (A : SlabData Ω CSpace RSpace m E) :
    (i : Option (Fin m)) → Ω → Option.elim i RSpace E
  | none => A.R
  | some j => A.S j

/-- Lemma 5.5 (`lem:var-slabs`): mutual conditional independence, including the remainder. -/
def SlabMutual [StandardBorelSpace Ω] (A : SlabData Ω CSpace RSpace m E)
    (hP : IsProbabilityMeasure A.P) (hC : Measurable A.C) : Prop :=
  letI : IsProbabilityMeasure A.P := hP
  letI : (i : Option (Fin m)) → MeasurableSpace (Option.elim i RSpace E) :=
    pieceMeasurable RSpace E
  iCondIndepFun (MeasurableSpace.comap A.C inferInstance) hC.comap_le (pieceFunctions A) A.P

/-- Lemma 5.5 (`lem:var-slabs`): joint state of all random elements.
Reading: conditional independence is a property of their joint law. -/
def jointState (A : SlabData Ω CSpace RSpace m E) (ω : Ω) :
    CSpace × ((∀ j, E j) × RSpace) := (A.C ω, (fun j => A.S j ω, A.R ω))

/-- Lemma 5.5 (`lem:var-slabs`): coordinate pieces on the canonical joint-state space. -/
def jointPieces (RSpace : Type) (E : Fin m → Type) :
    (i : Option (Fin m)) → (CSpace × ((∀ j, E j) × RSpace)) → Option.elim i RSpace E
  | none => fun z => z.2.2
  | some j => fun z => z.2.1 j

/-- Lemma 5.5 (`lem:var-slabs`): mutual conditional independence on the joint law.
Reading: the standard-Borel canonical state avoids restricting the original probability space. -/
def SlabMutualLaw [StandardBorelSpace CSpace] [StandardBorelSpace RSpace]
    [∀ j, StandardBorelSpace (E j)] (A : SlabData Ω CSpace RSpace m E)
    (hP : IsProbabilityMeasure A.P) : Prop :=
  letI : IsProbabilityMeasure A.P := hP
  letI : (i : Option (Fin m)) → MeasurableSpace (Option.elim i RSpace E) :=
    pieceMeasurable RSpace E
  iCondIndepFun (MeasurableSpace.comap
    (Prod.fst : CSpace × ((∀ j, E j) × RSpace) → CSpace) inferInstance)
    measurable_fst.comap_le (jointPieces RSpace E) (A.P.map (jointState A))

/-- Lemma 5.5 (`lem:var-slabs`), printed mutual-independence wrapper.
Reading: independence is encoded on the canonical joint law; the original probability space is
arbitrary. Joint measurability of each contribution is explicit in `SlabRegular`. -/
def LemVarSlabsStatement : Prop :=
  ∀ {Ω CSpace RSpace : Type} [MeasurableSpace Ω]
    [MeasurableSpace CSpace] [StandardBorelSpace CSpace]
    [MeasurableSpace RSpace] [StandardBorelSpace RSpace] {m : ℕ} {E : Fin m → Type}
    [∀ j, MeasurableSpace (E j)] [∀ j, StandardBorelSpace (E j)]
    (A : SlabData Ω CSpace RSpace m E), ∀ hreg : SlabRegular A, SlabL2 A →
    SlabMutualLaw A hreg.1 → ∀ B : SlabMoves A,
    SlabMovesRegular A B →
    SlabsHolds A B ∧ ∀ j, expCondVar (A.P.map A.C) (A.ν j) (A.O j) =
      ∫ ω, (ProbabilityTheory.condVar (MeasurableSpace.comap A.C inferInstance)
        (fun ω' => A.O j (A.C ω', A.S j ω')) A.P) ω ∂A.P

end SFLean.Variance
