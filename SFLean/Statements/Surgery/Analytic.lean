module

public import SFLean.Statements.Surgery.FiberDefs
public import SFLean.Statements.Surgery.Combinatorial

@[expose] public section

/-!
# Chapter 7: analytic result contracts at a fixed exposed fiber
Source: `06-surgery.tex`, Lemmas 7.3, 7.6–7.9 and 7.13.
Absolute continuity is expressed by equality on every measurable nonnegative test;
the optional kernel bridge packages the action as a Mathlib kernel.
-/
noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery
variable {I J Cell Grp P Skel : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp] [MeasurableSpace P]

/-- Lemma 7.3 (`lem:surgery-insertion`): disjoint integrated, absorbed and fixed opponent sets. -/
def InsertionSetup (F : Fiber I J P) (τ : I ≃ J) (O W X W₀ : Finset I) (ω : I → P) : Prop :=
  Disjoint O W ∧ Disjoint O X ∧ Disjoint W X ∧ W₀ ⊆ W ∧
  F.PermittedOn τ O ω ∧ F.PermittedOn τ X ω
/-- Lemma 7.3 (`lem:surgery-insertion`), part (1), (7.4),(7.5), as printed. -/
def LemSurgeryInsertionPart1Statement (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (ηg : ℝ≥0) : Prop :=
  System G D F → ηg ≤ 1/2 → H3at G D F ηg →
  ∀ (τ : I ≃ J) (O W X W₀ : Finset I) (ω : I → P), InsertionSetup F τ O W X W₀ ω →
    F.ZBlock τ O W X ω ≤ (∏ i ∈ W \ W₀, F.zhat τ O ω i) * F.ZBlock τ O W₀ X ω ∧
    ((∀ i ∈ W \ W₀, crossed G D i (τ i)) →
      (∀ i ∈ W \ W₀, ((1-ηg : ℝ≥0) : ℝ≥0∞) * F.K i (τ i) Set.univ ≤ F.zhat τ O ω i ∧
        F.zhat τ O ω i ≤ F.K i (τ i) Set.univ) ∧
      ((1-ηg : ℝ≥0) : ℝ≥0∞) ^ (W \ W₀).card *
        (∏ i ∈ W \ W₀, F.zhat τ O ω i) * F.ZBlock τ O W₀ X ω ≤ F.ZBlock τ O W X ω)
/-- Lemma 7.3 (`lem:surgery-insertion`), part (2), as printed. -/
def LemSurgeryInsertionPart2Statement (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (p : ComparisonData) : Prop :=
  System G D F → p.ηglob ≤ 1/2 → H3at G D F p.ηglob → H1at G D F p.Rint → H31at G D F p.η1 →
  ∀ (τ : I ≃ J) (O W X W₀ : Finset I) (ω : I → P) (N : ℕ),
    InsertionSetup F τ O W X W₀ ω → (∀ i ∈ W \ W₀, crossed G D i (τ i)) →
    (∀ i ∈ W \ W₀, #{k ∈ W ∪ X | k ≠ i ∧ G.dist (D.anch i) (D.anch k) ≤ p.Rint} ≤ N) →
    2 * (N : ℝ≥0) * p.η1 ≤ 1 →
    ((1 - 2 * (N : ℝ≥0) * p.η1 : ℝ≥0) : ℝ≥0∞) ^ (W \ W₀).card *
      (∏ i ∈ W \ W₀, F.zhat τ O ω i) * F.ZBlock τ O W₀ X ω ≤ F.ZBlock τ O W X ω
/-- Lemma 7.3 (`lem:surgery-insertion`), both parts, as printed. -/
def LemSurgeryInsertionStatement (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (p : ComparisonData) : Prop :=
  LemSurgeryInsertionPart1Statement G D F p.ηglob ∧ LemSurgeryInsertionPart2Statement G D F p

/-- Definition 7.5 (`def:surgery-move`): fixed-fiber standing assumptions of E₀, including (H5)(a). -/
def GoodFiber (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P)
    (RM : RouteMap G Skel) (p : ComparisonData) : Prop :=
  System G D F ∧ MassParameters p ∧ FiberHypotheses G D F p ∧ H5a D RM

/-- Lemma 7.6 (`lem:surgery-reverse`), part (1): positive finite target normalizer and normalized action. -/
def LemSurgeryReversePart1Statement (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (RM : RouteMap G Skel) (p : ComparisonData) : Prop :=
  GoodFiber G D F RM p → ∀ (a : Grp) (u : LabeledRoute G D a) (Γ : Skel) (σ : I ≃ J) (ω : I → P),
    0 < u.R RM σ Γ → F.PermittedOn σ univ ω →
    (∏ i ∈ u.selected, ((1 - p.ηglob : ℝ≥0) : ℝ≥0∞) ^ 2 * F.K i (ract σ u.perm i) Set.univ) ≤
      F.ZS (ract σ u.perm) u.selected ω ∧
    (((1-p.ηglob : ℝ≥0) : ℝ≥0∞) ^ 2 * p.zlo) ^ u.selected.card ≤ F.ZS (ract σ u.perm) u.selected ω ∧
    0 < (((1-p.ηglob : ℝ≥0) : ℝ≥0∞) ^ 2 * p.zlo) ^ u.selected.card ∧
    F.ZS (ract σ u.perm) u.selected ω ≠ ⊤ ∧
    F.qAct u.selected u.perm (fun τ => u.R RM τ Γ) (fun _ _ => 1) σ ω = u.R RM σ Γ

/-- Lemma 7.6 (`lem:surgery-reverse`), part (2): algebraic reverse identity, multiplied by Ξ.
This probe-level statement has no positivity assumptions; the physical quotient conditions are separate. -/
def ReverseDensityStatement (F : Fiber I J P) : Prop :=
  FiberLaws F → ∀ (S : Finset I) (π : Equiv.Perm I), (∀ i ∉ S, π i = i) →
  ∀ (rt : (I ≃ J) → ℝ≥0∞) (f : (I ≃ J) → (I → P) → ℝ≥0∞),
    (∀ τ, Measurable (f τ)) → ∀ x : I → P,
    (∑ σ : I ≃ J, ∫⁻ ω, F.Φ univ ω * F.qAct S π rt f σ ω ∂F.pathMeasure σ) =
      ∑ τ : I ≃ J, ∫⁻ ω, F.Φ univ ω * (F.cDens S π rt τ ω * f τ ω) ∂F.pathMeasure τ
/-- Lemma 7.6 (`lem:surgery-reverse`), part (2), on every nonnegative measurable test at μ_E. -/
def LemSurgeryReversePart2Statement (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (RM : RouteMap G Skel) (p : ComparisonData) : Prop :=
  GoodFiber G D F RM p → ∀ (a : Grp) (u : LabeledRoute G D a) (Γ : Skel),
    Measurable (fun x : State I J P => incoming D F RM u Γ x.matching x.paths) ∧
    (∀ᵐ x ∂F.μE, 0 < F.ZS x.matching u.selected x.paths ∧ F.ZS x.matching u.selected x.paths ≠ ⊤) ∧
    ∀ f : (I ≃ J) → (I → P) → ℝ≥0∞, (∀ τ, Measurable (f τ)) →
      F.mean (F.qAct u.selected u.perm (fun τ => u.R RM τ Γ) f) =
        F.mean (fun τ ω => incoming D F RM u Γ τ ω * f τ ω)

/-- Equation (7.7) (`eq:surgery-likelihood`): nonnegative version of the completed likelihood. -/
def likelihoodENN (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P)
    (RM : RouteMap G Skel) (a : Grp) (Γ : Skel) (σ : I ≃ J) (ω : I → P) : ℝ≥0∞ :=
  (1 - ∑ u : LabeledRoute G D a, u.R RM σ Γ) + ∑ u : LabeledRoute G D a, incoming D F RM u Γ σ ω
/-- Definition 7.5 (`def:surgery-move`): completed action on nonnegative measurable functions. -/
def completedAct (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P)
    (RM : RouteMap G Skel) (a : Grp) (Γ : Skel)
    (f : (I ≃ J) → (I → P) → ℝ≥0∞) (σ : I ≃ J) (ω : I → P) : ℝ≥0∞ :=
  (1 - ∑ u : LabeledRoute G D a, u.R RM σ Γ) * f σ ω +
    ∑ u : LabeledRoute G D a, F.qAct u.selected u.perm (fun τ => u.R RM τ Γ) f σ ω
/-- Lemma 7.6 (`lem:surgery-reverse`), part (3), including the real likelihood's finite interpretation. -/
def LemSurgeryReversePart3Statement (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (RM : RouteMap G Skel) (p : ComparisonData) : Prop :=
  GoodFiber G D F RM p → ∀ (a : Grp) (Γ : Skel),
    Measurable (likelihood D F RM a Γ) ∧
    (∀ᵐ x ∂F.μE, likelihoodENN G D F RM a Γ x.matching x.paths ≠ ⊤ ∧
      likelihoodENN G D F RM a Γ x.matching x.paths = ENNReal.ofReal (likelihood D F RM a Γ x)) ∧
    ∀ f : (I ≃ J) → (I → P) → ℝ≥0∞, (∀ τ, Measurable (f τ)) →
      F.mean (completedAct G D F RM a Γ f) =
        F.mean (fun τ ω => likelihoodENN G D F RM a Γ τ ω * f τ ω)
/-- Lemma 7.6 (`lem:surgery-reverse`), all three fixed-fiber parts. -/
def LemSurgeryReverseStatement (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (RM : RouteMap G Skel) (p : ComparisonData) : Prop :=
  LemSurgeryReversePart1Statement G D F RM p ∧ LemSurgeryReversePart2Statement G D F RM p ∧
    LemSurgeryReversePart3Statement G D F RM p

/-- Lemma 7.7 (`lem:surgery-easy`): all three exact identities under μ_E. -/
def LemSurgeryEasyStatement (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (RM : RouteMap G Skel) (p : ComparisonData) : Prop :=
  GoodFiber G D F RM p → ∀ (a b : Grp) (u : LabeledRoute G D a) (v : LabeledRoute G D b) (Γ Γ' : Skel),
    F.ip (incoming D F RM u Γ) (outgoing D RM v Γ') =
      F.mean (fun σ _ => u.R RM σ Γ * v.R RM (ract σ u.perm) Γ') ∧
    F.ip (outgoing D RM u Γ) (incoming D F RM v Γ') =
      F.mean (fun σ _ => u.R RM (ract σ v.perm) Γ * v.R RM σ Γ') ∧
    F.ip (outgoing D RM u Γ) (outgoing D RM v Γ') =
      F.mean (fun σ _ => u.R RM σ Γ * v.R RM σ Γ')

/-- Lemma 7.8 (`lem:surgery-four`), (7.9), including positivity of its divisors on permitted paths.
Formalized for labeled routes whose selected rows lie in one group (the only case used in Theorem 7.14); the paper states it for all π, π′ ∈ Π_E. -/
def FourIntegralStatement (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (p : ComparisonData) : Prop :=
  System G D F → MassParameters p → FiberHypotheses G D F p → ComparisonParameters p →
  BallBound G p.Rint p.Cint → ∀ (a b : Grp) (u : LabeledRoute G D a) (v : LabeledRoute G D b)
    (σ : I ≃ J) (ω : I → P), SourceAccessible D u v σ → F.PermittedOn σ (u.selected ∪ v.selected)ᶜ ω →
    (∀ z : I → P, F.PermittedOn σ univ z →
      0 < F.ZS σ u.selected z ∧ F.ZS σ u.selected z ≠ ⊤ ∧
      0 < F.ZS σ v.selected z ∧ F.ZS σ v.selected z ≠ ⊤) ∧
    fourIntegral D F u v σ ω ≤
      ENNReal.ofReal (p.G ^ (u.selected ∩ v.selected).card *
        encounterLoss p.ηloc (JR p.R (some u.1.toRoute) (some v.1.toRoute))) *
      F.ZS (ract σ (u.perm⁻¹ * v.perm⁻¹)) (u.selected ∪ v.selected) ω
/-- Lemma 7.8 (`lem:surgery-four`), (7.10): the conjugated second rate has the printed order. -/
def FourMatchingsStatement (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (RM : RouteMap G Skel) (p : ComparisonData) : Prop :=
  GoodFiber G D F RM p → ComparisonParameters p → BallBound G p.Rint p.Cint →
  ∀ (a b : Grp) (u : LabeledRoute G D a) (v : LabeledRoute G D b) (Γ Γ' : Skel),
    F.ip (incoming D F RM u Γ) (incoming D F RM v Γ') ≤
      ENNReal.ofReal (p.G ^ (u.selected ∩ v.selected).card *
        encounterLoss p.ηloc (JR p.R (some u.1.toRoute) (some v.1.toRoute))) *
      F.mean (fun σ _ => u.R RM (ract σ v.perm) Γ * v.R RM (ract σ (conjugate u.perm v.perm)) Γ')
/-- Lemma 7.8 (`lem:surgery-four`): both displayed conclusions.
Formalized for labeled routes whose selected rows lie in one group (the only case used in Theorem 7.14); the paper states it for all π, π′ ∈ Π_E. -/
def LemSurgeryFourStatement (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (RM : RouteMap G Skel) (p : ComparisonData) : Prop :=
  FourIntegralStatement G D F p ∧ FourMatchingsStatement G D F RM p

/-- Lemma 7.9 (`lem:surgery-exact`), part (1): separated selected rows have trivial checks. -/
def ExactChecksStatement (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P) : Prop :=
  GeomLaws G → ∀ (Rint R : ℕ), Rint ≤ R → H1at G D F Rint →
  ∀ (a b : Grp) (u : LabeledRoute G D a) (v : LabeledRoute G D b),
    JR R (some u.1.toRoute) (some v.1.toRoute) = 0 →
    ∀ i ∈ u.selected, ∀ k ∈ v.selected, F.ok i k = Set.univ
/-- Lemma 7.9 (`lem:surgery-exact`), part (3), with only the printed (H1)–(H3).
The conditional equality uses the source-accessibility setting of Lemma 7.8. -/
def LemSurgeryExactPart3Statement (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (RM : RouteMap G Skel) (p : ComparisonData) : Prop :=
  System G D F → MassParameters p → H1at G D F p.Rint → H2at G D F p.zlo p.zhi →
  H3at G D F p.ηglob → H5a D RM → max p.Rint 1 ≤ p.R →
  ∀ (a b : Grp) (u : LabeledRoute G D a) (v : LabeledRoute G D b),
    JR p.R (some u.1.toRoute) (some v.1.toRoute) = 0 →
    (∀ (σ : I ≃ J) (ω : I → P), SourceAccessible D u v σ →
      F.PermittedOn σ (u.selected ∪ v.selected)ᶜ ω →
      fourIntegral D F u v σ ω = F.ZS (ract σ (u.perm⁻¹ * v.perm⁻¹)) (u.selected ∪ v.selected) ω) ∧
    (∀ Γ Γ', F.ip (incoming D F RM u Γ) (incoming D F RM v Γ') =
      F.mean (fun σ _ => u.R RM (ract σ v.perm) Γ * v.R RM (ract σ u.perm) Γ'))
/-- Lemma 7.9 (`lem:surgery-exact`): the complete deterministic and analytic conclusions. -/
def LemSurgeryExactStatement (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (RM : RouteMap G Skel) (p : ComparisonData) : Prop :=
  ExactCombinatorialStatement G D ∧ ExactChecksStatement G D F ∧ LemSurgeryExactPart3Statement G D F RM p

end SFLean.Surgery
