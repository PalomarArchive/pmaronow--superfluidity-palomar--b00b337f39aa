module

public import SFLean.Statements.Surgery.Bridges
public import Mathlib.MeasureTheory.MeasurableSpace.Instances

@[expose] public section

/-!
# Surgery proof-node contracts
Source: Chapter 7 (`sec:surgery`).
Every dependency is an explicit implication. No node is a field of the data model.
The nodes state the explicit hypotheses used by the conditional assemblies.
-/
noncomputable section
open MeasureTheory Finset
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery
variable {I J Cell Grp P Skel : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp] [MeasurableSpace P]

/-- Definition 7.5 / Lemma 7.8 (`def:surgery-move`): route API and four-matching reindexing. -/
def NodeA1Statement (G : CellGeom Cell) (D : RowData I J Cell Grp) : Prop :=
  LabelingApiStatement G D ∧ ReindexFourStatement I J
/-- Definition 7.5 (`def:surgery-move`): coverage and support for the finite route indices. -/
def NodeA1IndexStatement (G : CellGeom Cell) (D : RowData I J Cell Grp) : Prop :=
  NodeA1Statement G D → ActiveRouteIndexStatement G D
/-- Definition 7.5 (`def:surgery-move`): the label-sum probe, split from outgoing mass. -/
def NodeA2RateStatement (G : CellGeom Cell) (D : RowData I J Cell Grp) : Prop :=
  RateNormalizationStatement G D
/-- Definition 7.5 (`def:surgery-move`): outgoing mass from coverage and label normalization. -/
def NodeA2Statement (G : CellGeom Cell) (D : RowData I J Cell Grp) (RM : RouteMap G Skel) : Prop :=
  ActiveRouteIndexStatement G D → RateNormalizationStatement G D → OutgoingMassStatement G D RM
/-- Lemma 7.4 (`lem:surgery-sectors`): the four crossed-pairing sectors. -/
def NodeA3Statement (G : CellGeom Cell) (D : RowData I J Cell Grp) : Prop :=
  NodeA1Statement G D → ActiveRouteIndexStatement G D → SectorsCombinatorialStatement G D
/-- Lemmas 7.9 and 7.13 (`lem:surgery-exact`): geometry, exact rates and cross-group identities. -/
def NodeA4Statement (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P)
    (RM : RouteMap G Skel) : Prop :=
  ActiveRouteIndexStatement G D → NearFarGeometryStatement G D ∧ ExactCombinatorialStatement G D ∧
    ExactChecksStatement G D F ∧ LemSurgeryCrossPart1Statement G D RM
/-- Lemma 7.11 (`lem:surgery-fields`): field changes, conjugated support and vulnerable containment. -/
def NodeA5Statement (G : CellGeom Cell) (D : RowData I J Cell Grp) : Prop :=
  ActiveRouteIndexStatement G D → LemSurgeryFieldsStatement G D
/-- Lemma 7.12 (`lem:surgery-labels`): pointwise relaxed-test estimate. -/
def NodeA6Statement (G : CellGeom Cell) (D : RowData I J Cell Grp) (RM : RouteMap G Skel) : Prop :=
  LemSurgeryFieldsStatement G D → ScalarEstimatesStatement → RelaxedTestsStatement G D RM
/-- Lemma 7.12 (`lem:surgery-labels`): shared-cell summation and the printed bound. -/
def NodeA7Statement (G : CellGeom Cell) (D : RowData I J Cell Grp) (RM : RouteMap G Skel) : Prop :=
  RelaxedTestsStatement G D RM → RateNormalizationStatement G D → ScalarEstimatesStatement →
    SharedCellSumStatement G D RM ∧ LemSurgeryLabelsStatement G D RM
/-- Lemma 7.12 / Theorem 7.14 (`lem:surgery-labels`): elementary scalar estimates. -/
def NodeA8Statement : Prop := ScalarEstimatesStatement
/-- Theorem 7.14 (`thm:surgery`), Step 3: indicator stability from field changes. -/
def NodeA9Statement (G : CellGeom Cell) (D : RowData I J Cell Grp) (RM : RouteMap G Skel) : Prop :=
  LemSurgeryFieldsStatement G D → IndicatorStabilityStatement G D RM
/-- Theorem 7.14 (`thm:surgery`), Steps 4–6: deterministic signed bound. -/
def NodeA10Statement (G : CellGeom Cell) (D : RowData I J Cell Grp) (RM : RouteMap G Skel) : Prop :=
  ExactCombinatorialStatement G D → SharedCellSumStatement G D RM → LemSurgeryLabelsStatement G D RM →
    IndicatorStabilityStatement G D RM → ScalarEstimatesStatement → PointwiseSameGroupStatement G D RM
/-- Lemma 7.13 (`lem:surgery-cross`), part (3): pointwise cross-group summation. -/
def NodeA11Statement (G : CellGeom Cell) (D : RowData I J Cell Grp) (RM : RouteMap G Skel) : Prop :=
  OutgoingMassStatement G D RM → LemSurgeryCrossPart1Statement G D RM → ScalarEstimatesStatement →
    PointwiseCrossGroupStatement G D RM
/-- Lemma 7.13 (`lem:surgery-cross`), part (4): interpolation of an imported endpoint estimate. -/
def NodeA12Statement : Prop := ExponentialInterpolationStatement

/-- Equation (7.3) (`eq:surgery-split`): Probe 1's three marginal lemmas. -/
def NodeB1Statement (I P : Type*) [DecidableEq I] [MeasurableSpace P] : Prop := MarginalToolkitStatement I P
/-- Lemma 7.9 (`lem:surgery-exact`): disjoint-block factorization beyond the probe. -/
def NodeB1FactorStatement (F : Fiber I J P) : Prop :=
  NodeB1Statement I P → BlockFactorizationStatement F
/-- Equation (7.3) (`eq:surgery-split`): Probe 3's measurable split. -/
def NodeB2SplitStatement (F : Fiber I J P) : Prop := NodeB1Statement I P → SplitStatement F
/-- Definition 7.1 (`def:surgery-system`): matching law and marginal expectation toolkit. -/
def NodeB2Statement (F : Fiber I J P) : Prop :=
  NodeB1Statement I P → BlockFactorizationStatement F → SplitStatement F → FiberMeasureStatement F
/-- Lemma 7.3 (`lem:surgery-insertion`), part (1): deletion and global insertion. -/
def NodeB3Statement (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P)
    (p : ComparisonData) : Prop :=
  SplitStatement F → BlockFactorizationStatement F → FiberMeasureStatement F →
    LemSurgeryInsertionPart1Statement G D F p.ηglob
/-- Lemma 7.3 (`lem:surgery-insertion`), part (2): the one-opponent union bound. -/
def NodeB4Statement (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P)
    (p : ComparisonData) : Prop :=
  LemSurgeryInsertionPart1Statement G D F p.ηglob → LemSurgeryInsertionPart2Statement G D F p
/-- Lemma 7.6 (`lem:surgery-reverse`), part (1): positive target normalizers and normalized action. -/
def NodeB5Statement (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P)
    (RM : RouteMap G Skel) (p : ComparisonData) : Prop :=
  SectorsCombinatorialStatement G D → LemSurgeryInsertionPart1Statement G D F p.ηglob →
    FiberMeasureStatement F → LemSurgeryReversePart1Statement G D F RM p
/-- Lemma 7.6 (`lem:surgery-reverse`), part (2): Probe 4's general reverse identity. -/
def NodeB6Statement (F : Fiber I J P) : Prop :=
  NodeB1Statement I P → SplitStatement F → ReverseDensityStatement F
/-- Lemmas 7.6, 7.7 (`lem:surgery-easy`): normalization, likelihood and L² bounds. -/
def NodeB7Statement (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P)
    (RM : RouteMap G Skel) (p : ComparisonData) : Prop :=
  ActiveRouteIndexStatement G D → OutgoingMassStatement G D RM → FiberMeasureStatement F →
    LemSurgeryReversePart1Statement G D F RM p → ReverseDensityStatement F →
    FourMatchingsStatement G D F RM p →
    LemSurgeryReversePart2Statement G D F RM p ∧ LemSurgeryReversePart3Statement G D F RM p ∧
      LemSurgeryEasyStatement G D F RM p ∧ DensityL2Statement G D F RM p
/-- Lemma 7.8 (`lem:surgery-four`), Steps 1–2: masses and near/far normalizers. -/
def NodeB8Statement (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P)
    (p : ComparisonData) : Prop :=
  NearFarGeometryStatement G D → SectorsCombinatorialStatement G D →
    LemSurgeryInsertionPart1Statement G D F p.ηglob → LemSurgeryInsertionPart2Statement G D F p →
    BlockFactorizationStatement F → FourMassesStatement G D F p ∧ NearFarSandwichStatement G D F p
/-- Lemma 7.8 (`lem:surgery-four`), Steps 3–5: cancellation and the scalar ratio. -/
def NodeB9Statement (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P)
    (p : ComparisonData) : Prop :=
  FourMassesStatement G D F p → NearFarSandwichStatement G D F p → BlockFactorizationStatement F →
    FourIntegralStatement G D F p
/-- Lemma 7.8 (`lem:surgery-four`), consequence: split and reindex by the composed matching. -/
def NodeB10Statement (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P)
    (RM : RouteMap G Skel) (p : ComparisonData) : Prop :=
  ReindexFourStatement I J → FiberMeasureStatement F → ReverseDensityStatement F →
    FourIntegralStatement G D F p → FourMatchingsStatement G D F RM p
/-- Lemma 7.9 (`lem:surgery-exact`), part (3): equality without the extra local-error assumption. -/
def NodeB11Statement (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P)
    (RM : RouteMap G Skel) (p : ComparisonData) : Prop :=
  ExactCombinatorialStatement G D → ExactChecksStatement G D F → BlockFactorizationStatement F →
    LemSurgeryInsertionPart1Statement G D F p.ηglob → FiberMeasureStatement F →
    LemSurgeryExactPart3Statement G D F RM p
/-- Lemma 7.13 (`lem:surgery-cross`), parts (2),(3): signed cross-group fiber estimates. -/
def NodeB12Statement (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P)
    (RM : RouteMap G Skel) (p : ComparisonData) : Prop :=
  LemSurgeryCrossPart1Statement G D RM → LemSurgeryEasyStatement G D F RM p →
    FourMatchingsStatement G D F RM p → LemSurgeryExactPart3Statement G D F RM p →
    DensityL2Statement G D F RM p → PointwiseCrossGroupStatement G D RM →
    LemSurgeryCrossPart2Statement G D F RM p ∧ FiberCrossGroupStatement G D F RM p
/-- Theorem 7.14 (`thm:surgery`), Steps 1–2: signed expansion before pointwise integration. -/
def NodeB13Statement (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P)
    (RM : RouteMap G Skel) (p : ComparisonData) : Prop :=
  LemSurgeryEasyStatement G D F RM p → DensityL2Statement G D F RM p →
    FourMatchingsStatement G D F RM p → FiberFourTermExpansionStatement G D F RM p

/-- Definition 7.1 / Theorem 7.14 (`def:surgery-system`): non-vacuous corrected V1 test.
Reading: four cells and four rows per cell, a positive rate and total outgoing rate one.
The draft's two rows per cell and unit individual rate cannot satisfy the printed threshold. -/
def NodeV1Statement : Prop :=
  ∃ (G : CellGeom (Fin 4)) (D : RowData (Fin 4 × Fin 4) (Fin 4 × Fin 4) (Fin 4) (Fin 1))
    (F : Fiber (Fin 4 × Fin 4) (Fin 4 × Fin 4) Bool) (RM : RouteMap G Bool) (p : ComparisonData),
    GoodFiber G D F RM p ∧ ComparisonParameters p ∧ BallBound G p.Rint p.Cint ∧ p.R+2 ≤ p.Rc ∧
    D.Λact = univ ∧ D.mstar = 4 ∧ D.M = 4 ∧ (∀ a v, (cellRows D a v).card = 4) ∧
    (∃ i k, i ≠ k ∧ F.ok i k ≠ Set.univ ∧ F.ok i k ≠ ∅) ∧
    (∃ B₁ B₂ Γ, RM.route B₁ Γ ≠ RM.route B₂ Γ) ∧
    (∃ (σ : (Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4)) (Γ : Bool) (u : LabeledRoute G D 0),
      0 < u.R RM σ Γ ∧ u.R RM σ Γ < 1 ∧ (∑ v : LabeledRoute G D 0, v.R RM σ Γ) = 1) ∧
    (∀ i j, 0 < F.K i j {true} ∧ 0 < F.K i j {false}) ∧
    ∃ lam εmax crec Cch : ℝ, 1 ≤ lam ∧ (D.M : ℝ) ≤ lam*D.mstar ∧ 0 < εmax ∧ 0 ≤ Cch ∧
      Real.log 4 + Cch*εmax ≤ crec ∧ epsilon D.mstar p.G lam p.ηloc ≤ εmax ∧
      ∀ (σ : (Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4)) (Γ Γ' : Bool),
        H5c RM p.R p.Rc Cch Γ Γ' (vuln D 0 σ) (bad D 0 σ)

/-- Lemma 7.8 (`lem:surgery-four`), Step 1: optional bridge to both concrete cell lattices. -/
def NodeA13Statement : Prop := LatticeBallStatement
/-- Definition 7.5 / Lemma 7.13 (`def:surgery-move`): optional kernels and signed-integral bridge. -/
def NodeB14Statement (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P)
    (RM : RouteMap G Skel) (p : ComparisonData) : Prop :=
  LemSurgeryReverseStatement G D F RM p → DensityL2Statement G D F RM p →
    KernelRealizationStatement G D F RM p ∧ SignedBochnerStatement G D F RM p

end SFLean.Surgery
