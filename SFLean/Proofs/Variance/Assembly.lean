module

public import SFLean.Statements.Variance.Nodes
public import SFLean.Imports.Variance.Ch03

@[expose] public section

/-!
# Complete conditional assembly of target L2
All unproved analytic nodes and all concrete slab facts are explicit hypotheses.
No proof-node module is imported. The final conjunction covers every main Chapter 5 result
and both cross-target glue interfaces.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SFLean.Variance

/-- Definition 5.1 (`def:var-completion`) follows from N0a. -/
theorem def_var_completion (h0a : NodeKernelBasicsStatement) : DefVarCompletionStatement := h0a.1

/-- Lemma 5.2 (`lem:var-hcr`), assembled from the explicit analytic nodes. -/
theorem lem_var_hcr (h0a : NodeKernelBasicsStatement) (h0b : NodeDensityFormulaStatement)
    (h0c : NodeChiSquareApiStatement) (h0d : NodeIntegralCompStatement)
    (h1 : NodeCauchySchwarzStatement) (h2 : NodeLikelihoodStatement)
    (h3 : NodeGainStatement) (h4 : NodeHcrStatement) : LemVarHcrStatement := by
  have hApi := h0c h0b
  obtain ⟨hGeneral, hAccepted⟩ := h3 h0a hApi h0d h1
  have hHcr : GeneralHcrStatement := h4 hApi h1 hGeneral
  intro X _ _ μ _ q hq hac
  have hLike := h2 h0a h0b μ q hq hac
  letI : IsMarkovKernel (completion q) := h0a.1 q hq
  refine ⟨hLike, ?_⟩
  intro O hO hL
  exact ⟨hGeneral μ (completion q) O hLike.1 hO hL,
    hAccepted μ q hq hac O hO hL, (hHcr μ (completion q) O hLike.1 hO hL).2⟩

/-- Lemma 5.3 (`lem:var-mixture`), unsigned and signed parts. -/
theorem lem_var_mixture (h0b : NodeDensityFormulaStatement) (h0c : NodeChiSquareApiStatement)
    (h0e : NodeMixtureApplyStatement) (h1 : NodeCauchySchwarzStatement)
    (h5 : NodeMixtureUnsignedStatement) (h6 : NodeMixtureSignedStatement) :
    LemVarMixtureStatement := by
  have hUnsigned : LemVarMixtureUnsignedCoreStatement := h5 h0e (h0c h0b)
  have hSigned : LemVarMixtureSignedCoreStatement := h6 hUnsigned h1 (h0c h0b)
  intro X G _ _ _ _ μ _ p _ Q _ L hm hL
  exact ⟨hUnsigned μ p Q L hm hL, fun hL2 => hSigned μ p Q L hm hL hL2⟩

/-- Lemma 5.4 (`lem:var-fibers`), including its literal standard-Borel wrapper. -/
theorem lem_var_fibers (h0b : NodeDensityFormulaStatement) (h7a : NodeFiberRectangleStatement)
    (h7b : NodeFiberConullStatement) (h8 : NodeFibersStatement) : LemVarFibersStatement :=
  (h8 h0b (h7b h7a)).2

/-- Lemma 5.4′, the gluing interface used in Theorem 7.14 Step 7 (`thm:surgery`). -/
theorem lem_var_fibers_gluing (h0b : NodeDensityFormulaStatement)
    (h9 : NodeFiberGluingStatement) : LemVarFibersGluingStatement := h9 h0b

/-- Lemma 5.5 (`lem:var-slabs`), from its generalized core and the mutual-independence bridge. -/
theorem lem_var_slabs (hCore : LemVarSlabsCoreStatement) (h15 : NodeSlabBridgeStatement) :
    LemVarSlabsStatement := by
  intro Ω CSpace RSpace _ _ _ _ _ m E _ _ A hr hL2 hMut B hB
  obtain ⟨hPairwise, hCondVar⟩ := h15 A hr hL2 hMut
  exact ⟨hCore A hr hL2 hPairwise B hB, hCondVar⟩

/-- The printed time range in Proposition 5.6 (`prop:var-one-slab`) gives at least one full slab. -/
theorem one_le_oneSlabCount (β δ : ℝ) (hδ : 0 < δ) (hδβ : δ < β) :
    1 ≤ oneSlabCount β δ := by
  apply (Nat.one_le_floor_iff (β / δ)).2
  apply (le_div_iff₀ hδ).2
  simpa using le_of_lt hδβ

/-- Proposition 5.6 (`prop:var-one-slab`), with its printed time range and count. -/
theorem prop_var_one_slab (hCore : PropVarOneSlabCoreStatement) : PropVarOneSlabStatement := by
  intro Ω CSpace RSpace Cut D M Path _ _ _ _ _ _ _ _ _ _ _ _ _ _ β δ hδ hδβ A hI Q g h hQ
  exact hCore (oneSlabCount β δ) (one_le_oneSlabCount β δ hδ hδβ) A hI Q g h hQ

/-- Chapter 3 import consumption for Proposition 5.6 (`prop:var-one-slab`).
This theorem exposes the exact concrete-data obligation to callers such as L1. -/
theorem prop_var_one_slab_of_import (hCore : PropVarOneSlabCoreStatement)
    {Ω CSpace RSpace Cut D M Path : Type} [MeasurableSpace Ω]
    [MeasurableSpace CSpace] [MeasurableSpace RSpace] [MeasurableSpace Cut]
    [MeasurableSpace D] [MeasurableSpace M] [MeasurableSpace Path]
    [MeasurableSpace.CountablyGenerated Cut] [MeasurableSpace.CountablyGenerated D]
    [MeasurableSpace.CountablyGenerated M] (n : ℕ) (hn : 1 ≤ n)
    (A : OneSlabData Ω CSpace RSpace Cut D M Path n) (hI : PropIdSlabsStatement A)
    (Q : Kernel (((Cut × Cut) × D) × M) (((Cut × Cut) × D) × M)) (g h : ℝ)
    (hQ : OneSlabMove A Q g h) :
    MemLp A.O 2 A.μ ∧ Integrable (fun z => A.φ z.1) (markedLaw A) ∧
      Integrable (fun z => A.φ z.1) (Q ∘ₘ markedLaw A) ∧
      0 < h ∧ (n : ℝ) * g ^ 2 / h ≤ variance A.O A.μ :=
  hCore n hn A hI Q g h hQ

/-- The complete L2 assembly: every main result follows if every mathematical proof node holds.
The sharp-model node N20 is a separate consistency check, not a hypothesis of the mathematics. -/
theorem variance_assembly
    (h0a : NodeKernelBasicsStatement) (h0b : NodeDensityFormulaStatement)
    (h0c : NodeChiSquareApiStatement) (h0d : NodeIntegralCompStatement)
    (h0e : NodeMixtureApplyStatement) (h1 : NodeCauchySchwarzStatement)
    (h2 : NodeLikelihoodStatement) (h3 : NodeGainStatement) (h4 : NodeHcrStatement)
    (h5 : NodeMixtureUnsignedStatement) (h6 : NodeMixtureSignedStatement)
    (h7a : NodeFiberRectangleStatement) (h7b : NodeFiberConullStatement)
    (h8 : NodeFibersStatement) (h9 : NodeFiberGluingStatement)
    (h10 : NodeConditionalMomentsStatement) (h11 : NodeConditionalOrthogonalityStatement)
    (h12 : NodeTotalVarianceStatement) (h13 : NodePieceGainStatement)
    (h14 : NodeSlabsStatement) (h15 : NodeSlabBridgeStatement)
    (h16 : NodeMarkedDisintegrationStatement) (h17 : NodeOneSlabComparisonStatement)
    (h18 : NodeOneSlabStatement) (h19 : NodeCompletionGlueStatement) :
    DefVarCompletionStatement ∧ LemVarHcrStatement ∧ LemVarMixtureStatement ∧
    LemVarFibersStatement ∧ LemVarSlabsStatement ∧ PropVarOneSlabStatement ∧
    LemVarFibersGluingStatement ∧ CompletionMixtureStatement ∧ AcceptedKernelTransferStatement := by
  have hApi := h0c h0b
  have hGeneral : GeneralGainStatement := (h3 h0a hApi h0d h1).1
  have hMoments : ConditionalMomentsStatement := h10 h0d
  have hOrthogonal : ConditionalOrthogonalityStatement := h11 hMoments
  have hTotal : TotalVarianceStatement := h12 hMoments hOrthogonal
  have hPieceGain : PieceGainIdentityStatement := h13 hApi h0d h1 hGeneral
  obtain ⟨hPieceHcr, hSlabs⟩ := h14 h1 hMoments hTotal hPieceGain
  have hFibers : LemVarFibersCoreStatement := (h8 h0b (h7b h7a)).1
  have hCompare : OneSlabComparisonStatement := h17 hFibers hGeneral hPieceHcr h16
  have hOneSlab : PropVarOneSlabCoreStatement := h18 hTotal h16 hCompare
  obtain ⟨hMixtureCompletion, hTransfer⟩ := h19 h0a
  exact ⟨def_var_completion h0a, lem_var_hcr h0a h0b h0c h0d h1 h2 h3 h4,
    lem_var_mixture h0b h0c h0e h1 h5 h6, lem_var_fibers h0b h7a h7b h8,
    lem_var_slabs hSlabs h15, prop_var_one_slab hOneSlab,
    lem_var_fibers_gluing h0b h9, hMixtureCompletion, hTransfer⟩

end SFLean.Variance
