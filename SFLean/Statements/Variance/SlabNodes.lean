module

public import SFLean.Statements.Variance.OneSlab
public import Mathlib.Probability.Kernel.Composition.CompProd

@[expose] public section

/-! Conditional-moment and slab-bridge contents for proof nodes N10–N18. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SFLean.Variance

/-- N10, Lemma 5.5 (`lem:var-slabs`): conditional means and residual second moments. -/
def ConditionalMomentsStatement : Prop :=
  ∀ {Ω CSpace RSpace : Type} [MeasurableSpace Ω] [MeasurableSpace CSpace]
    [MeasurableSpace RSpace] {m : ℕ} {E : Fin m → Type} [∀ j, MeasurableSpace (E j)]
    (A : SlabData Ω CSpace RSpace m E), SlabRegular A → SlabL2 A →
    MemLp (slabObservable A) 2 A.P ∧ MemLp (residualRemainder A) 2 A.P ∧
    ∀ j, MemLp (fun ω => conditionalMean (A.ν j) (A.O j) (A.C ω)) 2 A.P ∧
      MemLp (pieceResidual A j) 2 A.P ∧
      (∀ᵐ c ∂(A.P.map A.C), Integrable (fun s => A.O j (c, s)) (A.ν j c)) ∧
      Integrable (fun ω => pieceResidual A j ω ^ 2) A.P ∧
      Integrable (fun c => ∫ s, (A.O j (c, s) - conditionalMean (A.ν j) (A.O j) c) ^ 2
        ∂(A.ν j c)) (A.P.map A.C) ∧
      (∫ ω, pieceResidual A j ω ∂A.P) = 0 ∧
      (∫ ω, pieceResidual A j ω ^ 2 ∂A.P) = expCondVar (A.P.map A.C) (A.ν j) (A.O j) ∧
      0 ≤ expCondVar (A.P.map A.C) (A.ν j) (A.O j)

/-- N11, Lemma 5.5 (`lem:var-slabs`): orthogonality of residuals and the remaining term. -/
def ConditionalOrthogonalityStatement : Prop :=
  ∀ {Ω CSpace RSpace : Type} [MeasurableSpace Ω] [MeasurableSpace CSpace]
    [MeasurableSpace RSpace] {m : ℕ} {E : Fin m → Type} [∀ j, MeasurableSpace (E j)]
    (A : SlabData Ω CSpace RSpace m E), SlabRegular A → SlabL2 A → SlabPairwise A →
    (∀ j k, j ≠ k → Integrable (fun ω => pieceResidual A j ω * pieceResidual A k ω) A.P ∧
      (∫ ω, pieceResidual A j ω * pieceResidual A k ω ∂A.P) = 0) ∧
    ∀ j, Integrable (fun ω => pieceResidual A j ω * residualRemainder A ω) A.P ∧
      (∫ ω, pieceResidual A j ω * residualRemainder A ω ∂A.P) = 0

/-- N12, Lemma 5.5 (`eq:var-slabs`): first inequality of the lemma. -/
def TotalVarianceStatement : Prop :=
  ∀ {Ω CSpace RSpace : Type} [MeasurableSpace Ω] [MeasurableSpace CSpace]
    [MeasurableSpace RSpace] {m : ℕ} {E : Fin m → Type} [∀ j, MeasurableSpace (E j)]
    (A : SlabData Ω CSpace RSpace m E), SlabRegular A → SlabL2 A → SlabPairwise A →
    MemLp (slabObservable A) 2 A.P ∧
    (∑ j, expCondVar (A.P.map A.C) (A.ν j) (A.O j)) ≤ variance (slabObservable A) A.P

/-- N13, Lemma 5.5 (`lem:var-slabs`): normalized likelihood and integrated centered gain. -/
def PieceGainIdentityStatement : Prop :=
  ∀ {Ω CSpace RSpace : Type} [MeasurableSpace Ω] [MeasurableSpace CSpace]
    [MeasurableSpace RSpace] {m : ℕ} {E : Fin m → Type} [∀ j, MeasurableSpace (E j)]
    (A : SlabData Ω CSpace RSpace m E), SlabRegular A → SlabL2 A →
    ∀ (B : SlabMoves A), SlabMovesRegular A B → ∀ j,
    (∀ᵐ c ∂(A.P.map A.C), (∫⁻ s, B.L j c s ∂(A.ν j c)) = 1) ∧
    MemLp (fun z => (B.L j z.1 z.2).toReal - 1) 2 (A.P.map A.C ⊗ₘ A.ν j) ∧
    (∀ᵐ ω ∂A.P, Integrable (fun s' => A.O j (A.C ω, s')) (B.Q j (A.C ω, A.S j ω))) ∧
    Integrable (fun ω => (∫ s', A.O j (A.C ω, s') ∂(B.Q j (A.C ω, A.S j ω))) -
      A.O j (A.C ω, A.S j ω)) A.P ∧
    Integrable (fun z => (A.O j z - conditionalMean (A.ν j) (A.O j) z.1) *
      ((B.L j z.1 z.2).toReal - 1)) (A.P.map A.C ⊗ₘ A.ν j) ∧
    pieceGain A.P A.C (A.S j) (A.O j) (B.Q j) =
      ∫ z, (A.O j z - conditionalMean (A.ν j) (A.O j) z.1) *
        ((B.L j z.1 z.2).toReal - 1) ∂(A.P.map A.C ⊗ₘ A.ν j)

/-- N14, Lemma 5.5 (`lem:var-slabs`): one-piece integrated HCR, with the zero case. -/
def PieceHcrStatement : Prop :=
  ∀ {Ω CSpace RSpace : Type} [MeasurableSpace Ω] [MeasurableSpace CSpace]
    [MeasurableSpace RSpace] {m : ℕ} {E : Fin m → Type} [∀ j, MeasurableSpace (E j)]
    (A : SlabData Ω CSpace RSpace m E), SlabRegular A → SlabL2 A →
    ∀ (B : SlabMoves A), SlabMovesRegular A B → ∀ j,
    (∀ᵐ ω ∂A.P, Integrable (fun s' => A.O j (A.C ω, s')) (B.Q j (A.C ω, A.S j ω))) ∧
    Integrable (fun ω => (∫ s', A.O j (A.C ω, s') ∂(B.Q j (A.C ω, A.S j ω))) -
      A.O j (A.C ω, A.S j ω)) A.P ∧
    (hDiv (A.P.map A.C) (A.ν j) (B.L j) = 0 → pieceGain A.P A.C (A.S j) (A.O j) (B.Q j) = 0) ∧
    (pieceGain A.P A.C (A.S j) (A.O j) (B.Q j)) ^ 2 ≤
      (hDiv (A.P.map A.C) (A.ν j) (B.L j)).toReal * expCondVar (A.P.map A.C) (A.ν j) (A.O j)

/-- N15, Lemma 5.5 (`lem:var-slabs`): recover the kernel-form independence and condVar meaning. -/
def SlabIndependenceBridgeStatement : Prop :=
  ∀ {Ω CSpace RSpace : Type} [MeasurableSpace Ω]
    [MeasurableSpace CSpace] [StandardBorelSpace CSpace]
    [MeasurableSpace RSpace] [StandardBorelSpace RSpace] {m : ℕ} {E : Fin m → Type}
    [∀ j, MeasurableSpace (E j)] [∀ j, StandardBorelSpace (E j)]
    (A : SlabData Ω CSpace RSpace m E) (hr : SlabRegular A), SlabL2 A →
    SlabMutualLaw A hr.1 → SlabPairwise A ∧
    ∀ j, expCondVar (A.P.map A.C) (A.ν j) (A.O j) =
      ∫ ω, (ProbabilityTheory.condVar (MeasurableSpace.comap A.C inferInstance)
        (fun ω' => A.O j (A.C ω', A.S j ω')) A.P) ω ∂A.P

variable {Ω CSpace RSpace Cut D M Path : Type} [MeasurableSpace Ω]
  [MeasurableSpace CSpace] [MeasurableSpace RSpace] [MeasurableSpace Cut]
  [MeasurableSpace D] [MeasurableSpace M] [MeasurableSpace Path] {n : ℕ}

/-- N16, Proposition 5.6 (`prop:var-one-slab`): unmarked data supplied to the first inequality. -/
def slabReduction (A : OneSlabData Ω CSpace RSpace Cut D M Path n)
    (hc : ∀ j, Measurable (A.cutPair j)) : SlabData Ω CSpace RSpace n (fun _ => D) where
  P := A.Pbar
  C := A.C
  S := A.Dj
  R := A.R
  ν j := A.νδ.comap (A.cutPair j) (hc j)
  O j z := A.φ (A.cutPair j z.1, z.2)
  OR := A.OR

/-- N16, Proposition 5.6 (`prop:var-one-slab`): explicit law of data and marks at fixed cuts. -/
def markedConditional (A : OneSlabData Ω CSpace RSpace Cut D M Path n) :
    Kernel (Cut × Cut) (D × M) := A.νδ ⊗ₖ A.marking

/-- N16, Proposition 5.6 (`prop:var-one-slab`): reattach fixed cuts to the marked fibre law. -/
def markedFiber (A : OneSlabData Ω CSpace RSpace Cut D M Path n) :
    Kernel (Cut × Cut) (((Cut × Cut) × D) × M) :=
  (Kernel.id ×ₖ markedConditional A).map (fun z => ((z.1, z.2.1), z.2.2))

/-- N16, Proposition 5.6 (`prop:var-one-slab`): explicit disintegration and Chapter 3 transfer. -/
def MarkedDisintegrationStatement : Prop :=
  ∀ {Ω CSpace RSpace Cut D M Path : Type} [MeasurableSpace Ω]
    [MeasurableSpace CSpace] [MeasurableSpace RSpace] [MeasurableSpace Cut]
    [MeasurableSpace D] [MeasurableSpace M] [MeasurableSpace Path]
    (n : ℕ), 1 ≤ n → ∀ (A : OneSlabData Ω CSpace RSpace Cut D M Path n),
    OneSlabInputs A →
    IsMarkovKernel (markedFiber A) ∧ DisintegrationHolds (markedLaw A) cutsOf (markedFiber A) ∧
    A.μδ = (A.μδ.map Prod.fst) ⊗ₘ A.νδ ∧
    ∀ hc : ∀ j, Measurable (A.cutPair j),
      SlabRegular (slabReduction A hc) ∧ SlabL2 (slabReduction A hc) ∧
      SlabPairwise (slabReduction A hc) ∧
      ∀ j, A.Pbar.map (fun ω => A.cutPair j (A.C ω)) = A.μδ.map Prod.fst

/-- N17, Proposition 5.6 (`prop:var-one-slab`): identify each piece's divergence and gain.
The comparison is expressed as integrated HCR with the original unmarked conditional variance. -/
def OneSlabComparisonStatement : Prop :=
  ∀ {Ω CSpace RSpace Cut D M Path : Type} [MeasurableSpace Ω]
    [MeasurableSpace CSpace] [MeasurableSpace RSpace] [MeasurableSpace Cut]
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

end SFLean.Variance
