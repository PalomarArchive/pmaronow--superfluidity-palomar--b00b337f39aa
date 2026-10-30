module

public import SFLean.Statements.Variance.FixesV2
public import SFLean.Proofs.Variance.Assembly
public import SFLean.Proofs.Variance.KernelBasics
public import SFLean.Proofs.Variance.DensityFormula
public import SFLean.Proofs.Variance.ChiSquareApi
public import SFLean.Proofs.Variance.IntegralComp
public import SFLean.Proofs.Variance.CauchySchwarz
public import SFLean.Proofs.Variance.Gain
public import SFLean.Proofs.Variance.ConditionalMoments
public import SFLean.Proofs.Variance.ConditionalOrthogonality
public import SFLean.Proofs.Variance.TotalVariance
public import SFLean.Proofs.Variance.PieceGain
public import SFLean.Proofs.Variance.Slabs
public import SFLean.Proofs.Variance.FiberRectangle
public import SFLean.Proofs.Variance.FiberConull
public import SFLean.Proofs.Variance.Fibers

@[expose] public section

/-!
# Repaired Proposition 5.6 assembly
The new hypotheses are N16V2, N17V2 and N18V2. Their ancestors are supplied by the merged writer
proofs. The frozen N16 contract is never an assembly hypothesis. The original standard-Borel
Proposition 5.6 wrapper remains a consequence, since standard Borel spaces have measurable singletons.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SFLean.Variance

/-- Proposition 5.6 (`prop:var-one-slab`): discharge the unaffected ancestors using proved nodes. -/
theorem one_slab_ancestors_v2 :
    LemVarFibersCoreStatement ∧ GeneralGainStatement ∧ PieceHcrStatement ∧ TotalVarianceStatement := by
  have hApi : ChiSquareApiStatement := node_chi_square_api node_density_formula
  have hGeneral : GeneralGainStatement :=
    (node_gain node_kernel_basics hApi node_integral_comp node_cauchy_schwarz).1
  have hMoments : ConditionalMomentsStatement := node_conditional_moments node_integral_comp
  have hOrthogonal : ConditionalOrthogonalityStatement := node_conditional_orthogonality hMoments
  have hTotal : TotalVarianceStatement := node_total_variance hMoments hOrthogonal
  have hPieceGain : PieceGainIdentityStatement :=
    node_piece_gain hApi node_integral_comp node_cauchy_schwarz hGeneral
  have hPieceHcr : PieceHcrStatement :=
    (node_slabs node_cauchy_schwarz hMoments hTotal hPieceGain).1
  have hFibers : LemVarFibersCoreStatement :=
    (node_fibers node_density_formula (node_fiber_conull node_fiber_rectangle)).1
  exact ⟨hFibers, hGeneral, hPieceHcr, hTotal⟩

/-- Proposition 5.6 (`eq:var-one-slab`): the repaired generalized core from only the V2 nodes. -/
theorem prop_var_one_slab_core_v2 (h16 : NodeMarkedDisintegrationStatementV2)
    (h17 : NodeOneSlabComparisonStatementV2) (h18 : NodeOneSlabStatementV2) :
    PropVarOneSlabCoreStatementV2 := by
  obtain ⟨hFibers, hGeneral, hPieceHcr, hTotal⟩ := one_slab_ancestors_v2
  have hCompare : OneSlabComparisonStatementV2 := h17 hFibers hGeneral hPieceHcr h16
  exact (h18 hTotal h16 hCompare : PropVarOneSlabCoreStatementV2)

/-- Proposition 5.6 (`prop:var-one-slab`): derive the V2 printed-time wrapper from the V2 core. -/
theorem prop_var_one_slab_v2_of_core (hCore : PropVarOneSlabCoreStatementV2) :
    PropVarOneSlabStatementV2 := by
  intro Ω CSpace RSpace Cut D M Path _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ β δ hδ hδβ A hI Q g h hQ
  exact hCore (oneSlabCount β δ) (one_le_oneSlabCount β δ hδ hδβ) A hI Q g h hQ

/-- Proposition 5.6 (`prop:var-one-slab`): standard Borel supplies the V2 singleton requirement. -/
theorem prop_var_one_slab_v2_to_frozen (hV2 : PropVarOneSlabStatementV2) :
    PropVarOneSlabStatement := by
  intro Ω CSpace RSpace Cut D M Path _ _ _ _ _ _ _ _ _ _ _ _ _ _ β δ hδ hδβ A hI Q g h hQ
  exact hV2 β δ hδ hδβ A hI Q g h hQ

/-- Proposition 5.6 (`prop:var-one-slab`): adding the redundant singleton binder preserves the wrapper. -/
theorem prop_var_one_slab_frozen_to_v2 (hFrozen : PropVarOneSlabStatement) :
    PropVarOneSlabStatementV2 := by
  intro Ω CSpace RSpace Cut D M Path _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ β δ hδ hδβ A hI Q g h hQ
  exact hFrozen β δ hδ hδβ A hI Q g h hQ

/-- Proposition 5.6 (`prop:var-one-slab`): the standard-Borel V1 and V2 wrappers are equivalent. -/
theorem prop_var_one_slab_v2_iff_frozen :
    PropVarOneSlabStatementV2 ↔ PropVarOneSlabStatement :=
  ⟨prop_var_one_slab_v2_to_frozen, prop_var_one_slab_frozen_to_v2⟩

/-- Proposition 5.6 (`prop:var-one-slab`): main V2 result from the three remaining writer obligations. -/
theorem prop_var_one_slab_v2 (h16 : NodeMarkedDisintegrationStatementV2)
    (h17 : NodeOneSlabComparisonStatementV2) (h18 : NodeOneSlabStatementV2) :
    PropVarOneSlabStatementV2 :=
  prop_var_one_slab_v2_of_core (prop_var_one_slab_core_v2 h16 h17 h18)

/-- Proposition 5.6 (`prop:var-one-slab`): recover the frozen standard-Borel main statement safely. -/
theorem prop_var_one_slab_from_v2_nodes (h16 : NodeMarkedDisintegrationStatementV2)
    (h17 : NodeOneSlabComparisonStatementV2) (h18 : NodeOneSlabStatementV2) :
    PropVarOneSlabStatement :=
  prop_var_one_slab_v2_to_frozen (prop_var_one_slab_v2 h16 h17 h18)

/-- Proposition 5.6 (`prop:var-one-slab`): V2 concrete-data entry point for the Chapter 3 import.
Only the cut-singleton binder differs from the frozen concrete-data core interface. -/
theorem prop_var_one_slab_of_import_v2 (hCore : PropVarOneSlabCoreStatementV2)
    {Ω CSpace RSpace Cut D M Path : Type} [MeasurableSpace Ω]
    [MeasurableSpace CSpace] [MeasurableSpace RSpace] [MeasurableSpace Cut]
    [MeasurableSingletonClass Cut] [MeasurableSpace D] [MeasurableSpace M] [MeasurableSpace Path]
    [MeasurableSpace.CountablyGenerated Cut] [MeasurableSpace.CountablyGenerated D]
    [MeasurableSpace.CountablyGenerated M] (n : ℕ) (hn : 1 ≤ n)
    (A : OneSlabData Ω CSpace RSpace Cut D M Path n) (hI : PropIdSlabsStatement A)
    (Q : Kernel (((Cut × Cut) × D) × M) (((Cut × Cut) × D) × M)) (g h : ℝ)
    (hQ : OneSlabMove A Q g h) :
    MemLp A.O 2 A.μ ∧ Integrable (fun z => A.φ z.1) (markedLaw A) ∧
      Integrable (fun z => A.φ z.1) (Q ∘ₘ markedLaw A) ∧
      0 < h ∧ (n : ℝ) * g ^ 2 / h ≤ variance A.O A.μ :=
  hCore n hn A hI Q g h hQ

/-- Proposition 5.6 (`eq:var-one-slab`): complete assembly of the repaired branch.
All unaffected ancestors are proved; N16V2, N17V2 and N18V2 remain explicit arguments. -/
theorem variance_assembly_v2 (h16 : NodeMarkedDisintegrationStatementV2)
    (h17 : NodeOneSlabComparisonStatementV2) (h18 : NodeOneSlabStatementV2) :
    PropVarOneSlabCoreStatementV2 ∧ PropVarOneSlabStatementV2 ∧ PropVarOneSlabStatement := by
  have hCore : PropVarOneSlabCoreStatementV2 := prop_var_one_slab_core_v2 h16 h17 h18
  have hMain : PropVarOneSlabStatementV2 := prop_var_one_slab_v2_of_core hCore
  exact ⟨hCore, hMain, prop_var_one_slab_v2_to_frozen hMain⟩

end SFLean.Variance
