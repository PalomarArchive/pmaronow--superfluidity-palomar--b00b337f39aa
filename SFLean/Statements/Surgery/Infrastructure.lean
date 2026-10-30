module

public import SFLean.Statements.Surgery.Analytic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

@[expose] public section

/-!
# Chapter 7: infrastructure and intermediate analytic contracts
Source: `06-surgery.tex`, (7.1)–(7.3) and Lemma 7.8, Steps 1–5.
These intermediate statements name the exact obligations given to individual writers.
-/
noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery
variable {I J Cell Grp P Skel : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp] [MeasurableSpace P]

/-- Equation (7.3) (`eq:surgery-split`): marginal congruence for measures agreeing on the block. -/
def MarginalCongrStatement (I P : Type*) [DecidableEq I] [MeasurableSpace P] : Prop :=
  ∀ {μ ν : I → Measure P} {S : Finset I}, (∀ i ∈ S, μ i = ν i) →
    ∀ f : (I → P) → ℝ≥0∞, lmarginal μ S f = lmarginal ν S f
/-- Equation (7.3) (`eq:surgery-split`): factors independent of the integrated block pull out. -/
def MarginalMulStatement (I P : Type*) [DecidableEq I] [MeasurableSpace P] : Prop :=
  ∀ {μ : I → Measure P} {S : Finset I} {g f : (I → P) → ℝ≥0∞},
    (∀ x y : I → P, (∀ i ∉ S, x i = y i) → g x = g y) → Measurable f → ∀ x : I → P,
    lmarginal μ S (fun z => g z * f z) x = g x * lmarginal μ S f x
/-- Definition 7.1 (`def:surgery-system`): marginal monotonicity on individually permitted paths. -/
def MarginalMonoStatement (I P : Type*) [DecidableEq I] [MeasurableSpace P] : Prop :=
  ∀ {μ : I → Measure P}, (∀ i, SigmaFinite (μ i)) → ∀ {S : Finset I} {Pm : I → Set P},
    (∀ i ∈ S, μ i (Pm i)ᶜ = 0) → ∀ {f g : (I → P) → ℝ≥0∞} (x : I → P),
    (∀ y : I → P, (∀ i ∈ S, y i ∈ Pm i) → (∀ i ∉ S, y i = x i) → f y ≤ g y) →
    lmarginal μ S f x ≤ lmarginal μ S g x
/-- Equation (7.3) (`eq:surgery-split`): the three marginal lemmas proved by Probe 1. -/
def MarginalToolkitStatement (I P : Type*) [DecidableEq I] [MeasurableSpace P] : Prop :=
  MarginalCongrStatement I P ∧ MarginalMulStatement I P ∧ MarginalMonoStatement I P

/-- Equation (7.3) (`eq:surgery-split`): measurable indicators, their split and its integral version. -/
def SplitStatement (F : Fiber I J P) : Prop :=
  FiberLaws F →
  (∀ S, Measurable (F.Φ S)) ∧ (∀ S, Measurable (F.Φin S)) ∧
  (∀ S ω, F.Φ univ ω = F.Φin Sᶜ ω * F.Φ S ω) ∧
  (∀ (τ : I ≃ J) (S : Finset I) {g : (I → P) → ℝ≥0∞}, Measurable g →
    (∀ x y : I → P, (∀ i ∉ S, x i = y i) → g x = g y) → ∀ x : I → P,
    (∫⁻ ω, F.Φ univ ω * g ω ∂F.pathMeasure τ) =
      lmarginal (fun i => F.K i (τ i)) Sᶜ (fun ω => F.Φin Sᶜ ω * g ω * F.ZS τ S ω) x)
/-- Lemma 7.9 (`lem:surgery-exact`): disjoint blocks without joining checks factorize. -/
def BlockFactorizationStatement (F : Fiber I J P) : Prop :=
  FiberLaws F → ∀ (τ : I ≃ J) (O S T : Finset I) (ω : I → P),
    Disjoint O (S ∪ T) → Disjoint S T →
    (∀ i ∈ S, ∀ k ∈ T, F.ok i k = Set.univ) →
    F.ZBlock τ O (S ∪ T) ∅ ω = F.ZBlock τ O S ∅ ω * F.ZBlock τ O T ∅ ω

/-- Definition 7.1 (`def:surgery-system`): normalization, sum formula and permitted-path support of μ_E. -/
def FiberMeasureStatement (F : Fiber I J P) : Prop :=
  FiberBase F → IsProbabilityMeasure F.μE ∧
    (∀ (τ : I ≃ J) (S : Finset I) (ω : I → P), F.ZS τ S ω ≠ ⊤) ∧
    (∀ f : (I ≃ J) → (I → P) → ℝ≥0∞, (∀ τ, Measurable (f τ)) →
      F.mean f = F.Ξ⁻¹ * ∑ τ : I ≃ J, ∫⁻ ω, F.Φ univ ω * f τ ω ∂F.pathMeasure τ) ∧
    (∀ᵐ x ∂F.μE, F.PermittedOn x.matching univ x.paths) ∧
    (∀ f : (I ≃ J) → ℝ, Integrable (fun x : State I J P => f x.matching) F.μE ∧
      (∫ x, f x.matching ∂F.μE) = F.matchingMean f)

/-- Lemma 7.8 (`lem:surgery-four`), (N1)–(N4): near/far geometry and the composed matching. -/
def NearFarGeometryStatement (G : CellGeom Cell) (D : RowData I J Cell Grp) : Prop :=
  GeomLaws G → ∀ R : ℕ, 1 ≤ R → ∀ (a b : Grp) (u : LabeledRoute G D a) (v : LabeledRoute G D b),
    u.selected ∩ v.selected ⊆ nearRows D R u v ∩ nearRows D R v u ∧
    Disjoint (farRows D R u v) v.selected ∧ Disjoint (farRows D R v u) u.selected ∧
    (nearRows D R u v).card + (nearRows D R v u).card ≤ 2 * JR R (some u.1.toRoute) (some v.1.toRoute) ∧
    (∀ i ∈ farRows D R u v, ∀ k ∈ v.selected, R < G.dist (D.anch i) (D.anch k)) ∧
    (∀ σ : I ≃ J,
      (∀ i ∈ u.selected \ v.selected, ract σ (u.perm⁻¹ * v.perm⁻¹) i = ract σ u.perm⁻¹ i) ∧
      (∀ i ∈ farRows D R v u, ract σ (u.perm⁻¹ * v.perm⁻¹) i = ract σ v.perm⁻¹ i))

/-- Lemma 7.8 (`lem:surgery-four`), Step 1: absorbed masses and the exact neighbor budget. -/
def FourMassesStatement (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (p : ComparisonData) : Prop :=
  System G D F → MassParameters p → FiberHypotheses G D F p → BallBound G p.Rint p.Cint →
  ∀ (a b : Grp) (u : LabeledRoute G D a) (v : LabeledRoute G D b) (σ : I ≃ J) (ω : I → P),
    SourceAccessible D u v σ → F.PermittedOn σ (u.selected ∪ v.selected)ᶜ ω →
    (∀ τ ∈ ({σ, ract σ u.perm⁻¹, ract σ v.perm⁻¹, ract σ (u.perm⁻¹ * v.perm⁻¹)} : Finset (I ≃ J)),
      ∀ i ∈ u.selected ∪ v.selected,
      ((1-p.ηglob : ℝ≥0) : ℝ≥0∞) * p.zlo ≤ F.zhat τ (u.selected ∪ v.selected)ᶜ ω i ∧
      F.zhat τ (u.selected ∪ v.selected)ᶜ ω i ≤ p.zhi) ∧
    (∀ i ∈ u.selected ∪ v.selected,
      #{k ∈ u.selected ∪ v.selected | k ≠ i ∧ G.dist (D.anch i) (D.anch k) ≤ p.Rint} ≤ 2*p.Cint-1)

/-- Lemma 7.8 (`lem:surgery-four`), Step 2, (7.12): near/far sandwich and positive far normalizers. -/
def NearFarSandwichStatement (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (p : ComparisonData) : Prop :=
  System G D F → MassParameters p → FiberHypotheses G D F p → ComparisonParameters p →
  BallBound G p.Rint p.Cint → ∀ (a b : Grp) (u : LabeledRoute G D a) (v : LabeledRoute G D b)
    (σ : I ≃ J), SourceAccessible D u v σ →
    ∀ τ ∈ ({σ, ract σ u.perm⁻¹} : Finset (I ≃ J)), ∀ ω : I → P,
    F.PermittedOn σ u.selectedᶜ ω →
    let O := (u.selected ∪ v.selected)ᶜ
    let C := nearRows D p.R u v
    let T := farRows D p.R u v
    0 < F.ZBlock τ O T ∅ ω ∧ F.ZBlock τ O T ∅ ω ≠ ⊤ ∧
    F.ZBlock τ O T (v.selected \ u.selected) ω = F.ZBlock τ O T ∅ ω ∧
    ((1-p.ηloc : ℝ≥0) : ℝ≥0∞) ^ C.card * (∏ i ∈ C, F.zhat τ O ω i) * F.ZBlock τ O T ∅ ω ≤
      F.ZS τ u.selected ω ∧
    F.ZS τ u.selected ω ≤ (∏ i ∈ C, F.zhat τ O ω i) * F.ZBlock τ O T ∅ ω

/-- Theorem 7.14 (`thm:surgery`), Step 1: L² control for each incoming density. -/
def DensityL2Statement (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (RM : RouteMap G Skel) (p : ComparisonData) : Prop :=
  GoodFiber G D F RM p → ComparisonParameters p → BallBound G p.Rint p.Cint →
  ∀ (a : Grp) (u : LabeledRoute G D a) (Γ : Skel),
    (∀ᵐ x ∂F.μE, incoming D F RM u Γ x.matching x.paths ≠ ⊤) ∧
    MemLp (fun x : State I J P => (incoming D F RM u Γ x.matching x.paths).toReal) 2 F.μE ∧
    F.ip (incoming D F RM u Γ) (incoming D F RM u Γ) ≤
      ENNReal.ofReal (p.G ^ u.1.toRoute.cells.length *
        encounterLoss p.ηloc (JR p.R (some u.1.toRoute) (some u.1.toRoute))) ∧
    F.ip (incoming D F RM u Γ) (incoming D F RM u Γ) ≠ ⊤

end SFLean.Surgery
