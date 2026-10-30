module

public import SFLean.Statements.Variance.AnalyticNodes
public import SFLean.Statements.Variance.SlabNodes
public import SFLean.Statements.Variance.Completion
public import SFLean.Statements.Variance.BoolModel

@[expose] public section

/-!
# L2 proof-node contracts
Every dependency is an explicit implication. Proof files import these statements, never sibling
proof files. N0 and N7 are refined into independently reviewable pieces to preserve completed probes.
-/
namespace SFLean.Variance

/-- N0a, Definition 5.1 (`def:var-completion`): kernel basics. Ported. -/
def NodeKernelBasicsStatement : Prop := KernelBasicsStatement

/-- N0b, Section 5.1 (`sec:var-hcr`): divergence from a supplied density. Ported. -/
def NodeDensityFormulaStatement : Prop := DensityFormulaStatement

/-- N0c, Section 5.1 (`sec:var-hcr`): the remaining chi-square API. -/
def NodeChiSquareApiStatement : Prop := NodeDensityFormulaStatement → ChiSquareApiStatement

/-- N0d, Lemma 5.2 (`eq:var-gain`): Bochner integral through composition. -/
def NodeIntegralCompStatement : Prop := IntegralCompStatement

/-- N0e, Lemma 5.3 (`lem:var-mixture`): the setwise mixture formula. Ported. -/
def NodeMixtureApplyStatement : Prop := MixtureApplyStatement

/-- N1, Lemma 5.2 proof (`lem:var-hcr`): squared Cauchy–Schwarz. -/
def NodeCauchySchwarzStatement : Prop := CauchySchwarzStatement

/-- N2, Lemma 5.2(1) (`eq:var-likelihood`): completion likelihood and divergence. Ported. -/
def NodeLikelihoodStatement : Prop :=
  NodeKernelBasicsStatement → NodeDensityFormulaStatement → LemVarHcrPart1CoreStatement

/-- N3, Lemma 5.2(2) (`eq:var-gain`): general and accepted-move identities. -/
def NodeGainStatement : Prop :=
  NodeKernelBasicsStatement → ChiSquareApiStatement → NodeIntegralCompStatement →
    NodeCauchySchwarzStatement → GeneralGainStatement ∧ CompletionGainStatement

/-- N4, Lemma 5.2(2) (`eq:var-hcr`): HCR for general probability kernels and the zero case. -/
def NodeHcrStatement : Prop :=
  ChiSquareApiStatement → NodeCauchySchwarzStatement → GeneralGainStatement → GeneralHcrStatement

/-- N5, Lemma 5.3 (`eq:var-mixture`): mixture density and unsigned expansion. -/
def NodeMixtureUnsignedStatement : Prop :=
  NodeMixtureApplyStatement → ChiSquareApiStatement → LemVarMixtureUnsignedCoreStatement

/-- N6, Lemma 5.3 (`eq:var-mixture-signed`): signed expansion and integrability. -/
def NodeMixtureSignedStatement : Prop :=
  LemVarMixtureUnsignedCoreStatement → NodeCauchySchwarzStatement →
    ChiSquareApiStatement → LemVarMixtureSignedCoreStatement

/-- N7a, Lemma 5.4 proof (`lem:var-fibers`): rectangle identity. Ported. -/
def NodeFiberRectangleStatement : Prop := FiberRectangleStatement

/-- N7b, Lemma 5.4 proof (`lem:var-fibers`): extract one conull set of normalized densities. -/
def NodeFiberConullStatement : Prop := NodeFiberRectangleStatement → FiberConullStatement

/-- N8, Lemma 5.4 (`eq:var-fibers`): divergence identity and literal standard-Borel wrapper. -/
def NodeFibersStatement : Prop :=
  NodeDensityFormulaStatement → FiberConullStatement →
    LemVarFibersCoreStatement ∧ LemVarFibersStatement

/-- N9, Lemma 5.4′ (`thm:surgery`, Step 7): glue jointly measurable fibre densities. -/
def NodeFiberGluingStatement : Prop :=
  NodeDensityFormulaStatement → LemVarFibersGluingStatement

/-- N10, Lemma 5.5 proof (`lem:var-slabs`): conditional means and residual moments. -/
def NodeConditionalMomentsStatement : Prop :=
  NodeIntegralCompStatement → ConditionalMomentsStatement

/-- N11, Lemma 5.5 proof (`lem:var-slabs`): orthogonality from conditional independence. -/
def NodeConditionalOrthogonalityStatement : Prop :=
  ConditionalMomentsStatement → ConditionalOrthogonalityStatement

/-- N12, Lemma 5.5 (`eq:var-slabs`): first inequality from the residual expansion. -/
def NodeTotalVarianceStatement : Prop :=
  ConditionalMomentsStatement → ConditionalOrthogonalityStatement → TotalVarianceStatement

/-- N13, Lemma 5.5 proof (`lem:var-slabs`): integrated gain identity and its integrability. -/
def NodePieceGainStatement : Prop :=
  ChiSquareApiStatement → NodeIntegralCompStatement → NodeCauchySchwarzStatement →
    GeneralGainStatement → PieceGainIdentityStatement

/-- N14, Lemma 5.5 (`eq:var-slabs`): integrated HCR and both core inequalities. -/
def NodeSlabsStatement : Prop :=
  NodeCauchySchwarzStatement → ConditionalMomentsStatement → TotalVarianceStatement →
    PieceGainIdentityStatement → PieceHcrStatement ∧ LemVarSlabsCoreStatement

/-- N15, Lemma 5.5 (`lem:var-slabs`): mutual-independence and conditional-variance bridge. -/
def NodeSlabBridgeStatement : Prop := SlabIndependenceBridgeStatement

/-- N16, Proposition 5.6 (`prop:var-one-slab`): explicit marked disintegration and slab laws. -/
def NodeMarkedDisintegrationStatement : Prop := MarkedDisintegrationStatement

/-- N17, Proposition 5.6 (`prop:var-one-slab`): marked gain/divergence comparison for every slab. -/
def NodeOneSlabComparisonStatement : Prop :=
  LemVarFibersCoreStatement → GeneralGainStatement → PieceHcrStatement →
    NodeMarkedDisintegrationStatement → OneSlabComparisonStatement

/-- N18, Proposition 5.6 (`eq:var-one-slab`): transfer variance through concatenation and conclude. -/
def NodeOneSlabStatement : Prop :=
  TotalVarianceStatement → NodeMarkedDisintegrationStatement → OneSlabComparisonStatement →
    PropVarOneSlabCoreStatement

/-- N19, completion and accepted-subkernel glue (`def:var-completion`, `thm:surgery`). -/
def NodeCompletionGlueStatement : Prop :=
  NodeKernelBasicsStatement → CompletionMixtureStatement ∧ AcceptedKernelTransferStatement

/-- N20, sharp Bool model (`lem:var-hcr`, `prop:var-one-slab`): non-vacuous equality case. -/
def NodeSharpBoolStatement : Prop := SharpBoolModelStatement

end SFLean.Variance
