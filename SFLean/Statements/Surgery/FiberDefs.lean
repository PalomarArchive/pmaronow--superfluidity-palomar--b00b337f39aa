module

public import SFLean.Statements.Surgery.AlgebraDefs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

/-!
# Chapter 7: conditional integrals and signed expressions
Source: `06-surgery.tex`, lines 109–165, 217–305, and 487–530.
All path laws are named. Real expectations of matching functions are finite sums.
Signed conclusions separately require finiteness of each nonnegative inner product.
-/
noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery
variable {I J Cell Grp P Skel : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp] [MeasurableSpace P]

/-- Definition 7.1 (`def:surgery-system`): valid fiber normalizer and its analytic laws. -/
def FiberBase (F : Fiber I J P) : Prop := FiberLaws F ∧ 0 < F.Ξ ∧ F.Ξ ≠ ⊤
/-- Definition 7.1 (`def:surgery-system`): standing properties at one exposed datum. -/
def System (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P) : Prop :=
  GeomLaws G ∧ RowLaws D ∧ FiberBase F
/-- Definition 7.2 (`def:surgery-hypotheses`): the four analytic hypothesis predicates at E. -/
def FiberHypotheses (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (p : ComparisonData) : Prop :=
  H1at G D F p.Rint ∧ H2at G D F p.zlo p.zhi ∧
  H3at G D F p.ηglob ∧ H31at G D F p.η1

namespace Fiber
/-- Lemma 7.3 (`lem:surgery-insertion`): opponents in T are individually permitted. -/
def PermittedOn (F : Fiber I J P) (τ : I ≃ J) (T : Finset I) (ω : I → P) : Prop :=
  ∀ k ∈ T, ω k ∈ F.permitted k (τ k)
/-- Lemma 7.3 (`lem:surgery-insertion`): the measure with fixed outside opponents absorbed. -/
def absorbed (F : Fiber I J P) (τ : I ≃ J) (O : Finset I) (ω : I → P) (i : I) : Measure P :=
  (F.K i (τ i)).restrict {x | ∀ k ∈ O, (x,ω k) ∈ F.ok i k}
/-- Lemma 7.3 (`lem:surgery-insertion`): the absorbed mass ẑ_i^τ. -/
def zhat (F : Fiber I J P) (τ : I ≃ J) (O : Finset I) (ω : I → P) (i : I) : ℝ≥0∞ :=
  F.absorbed τ O ω i Set.univ
/-- Lemma 7.3 (`lem:surgery-insertion`): retained internal and opponent checks on W. -/
def passBlock (F : Fiber I J P) (W X : Finset I) : Set (I → P) :=
  {ω | (∀ i ∈ W, ∀ k ∈ W, k ≠ i → (ω i,ω k) ∈ F.ok i k) ∧
    ∀ i ∈ W, ∀ k ∈ X, (ω i,ω k) ∈ F.ok i k}
/-- Lemma 7.3 (`lem:surgery-insertion`): Z_W(τ;ω_X) with O absorbed and all other rows deleted. -/
def ZBlock (F : Fiber I J P) (τ : I ≃ J) (O W X : Finset I) (ω : I → P) : ℝ≥0∞ :=
  lmarginal (fun i => F.absorbed τ O ω i) W ((F.passBlock W X).indicator 1) ω
/-- Definition 7.5 (`def:surgery-move`): action of one uncompleted surgery on nonnegative tests. -/
def qAct (F : Fiber I J P) (S : Finset I) (π : Equiv.Perm I) (rt : (I ≃ J) → ℝ≥0∞)
    (f : (I ≃ J) → (I → P) → ℝ≥0∞) (σ : I ≃ J) (ω : I → P) : ℝ≥0∞ :=
  rt σ * (lmarginal (fun i => F.K i (ract σ π i)) S (fun z => F.Φ S z * f (ract σ π) z) ω
    / F.ZS (ract σ π) S ω)
/-- Equation (7.6) (`eq:surgery-reverse`): incoming density; zero rate annihilates the quotient. -/
def cDens (F : Fiber I J P) (S : Finset I) (π : Equiv.Perm I) (rt : (I ≃ J) → ℝ≥0∞)
    (τ : I ≃ J) (ω : I → P) : ℝ≥0∞ :=
  rt (ract τ π⁻¹) * F.ZS (ract τ π⁻¹) S ω / F.ZS τ S ω
/-- Definition 7.1 (`def:surgery-system`): expectation under the explicitly constructed μ_E. -/
def mean (F : Fiber I J P) (f : (I ≃ J) → (I → P) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, f x.matching x.paths ∂F.μE
/-- Definition 7.1 (`def:surgery-system`): matching marginal expectation as a finite real sum.
FiberBase supplies the positivity and finiteness of the normalizing mass. -/
def matchingMean (F : Fiber I J P) (f : (I ≃ J) → ℝ) : ℝ :=
  ∑ τ : I ≃ J, (F.Z τ / F.Ξ).toReal * f τ
/-- Lemma 7.7 (`lem:surgery-easy`): nonnegative inner product under μ_E. -/
def ip (F : Fiber I J P) (f g : (I ≃ J) → (I → P) → ℝ≥0∞) : ℝ≥0∞ :=
  F.mean fun τ ω => f τ ω * g τ ω
end Fiber

/-- Equation (7.6) (`eq:surgery-reverse`): incoming density for a labeled route and skeleton. -/
def incoming {G : CellGeom Cell} (D : RowData I J Cell Grp) (F : Fiber I J P)
    (RM : RouteMap G Skel) {a : Grp} (p : LabeledRoute G D a) (Γ : Skel) :=
  F.cDens p.selected p.perm (fun τ => p.R RM τ Γ)
/-- Definition 7.5 (`def:surgery-move`): path-independent outgoing rate on a state. -/
def outgoing {G : CellGeom Cell} (D : RowData I J Cell Grp) (RM : RouteMap G Skel)
    {a : Grp} (p : LabeledRoute G D a) (Γ : Skel) : (I ≃ J) → (I → P) → ℝ≥0∞ :=
  fun τ _ => p.R RM τ Γ
/-- Lemma 7.13 (`lem:surgery-cross`): all four inner products are finite before conversion to reals. -/
def PairFinite {G : CellGeom Cell} (D : RowData I J Cell Grp) (F : Fiber I J P)
    (RM : RouteMap G Skel) {a b : Grp} (p : LabeledRoute G D a) (q : LabeledRoute G D b)
    (Γ Γ' : Skel) : Prop :=
  F.ip (incoming D F RM p Γ) (incoming D F RM q Γ') ≠ ⊤ ∧
  F.ip (incoming D F RM p Γ) (outgoing D RM q Γ') ≠ ⊤ ∧
  F.ip (outgoing D RM p Γ) (incoming D F RM q Γ') ≠ ⊤ ∧
  F.ip (outgoing D RM p Γ) (outgoing D RM q Γ') ≠ ⊤
/-- Lemma 7.13 (`lem:surgery-cross`): the real four-term signed expression.
Every result concerning this value includes PairFinite, so no infinite value is discarded. -/
def signedPair {G : CellGeom Cell} (D : RowData I J Cell Grp) (F : Fiber I J P)
    (RM : RouteMap G Skel) {a b : Grp} (p : LabeledRoute G D a) (q : LabeledRoute G D b)
    (Γ Γ' : Skel) : ℝ :=
  (F.ip (incoming D F RM p Γ) (incoming D F RM q Γ')).toReal -
    (F.ip (incoming D F RM p Γ) (outgoing D RM q Γ')).toReal -
    (F.ip (outgoing D RM p Γ) (incoming D F RM q Γ')).toReal +
    (F.ip (outgoing D RM p Γ) (outgoing D RM q Γ')).toReal
/-- Equation (7.7) (`eq:surgery-likelihood`): centered completed density as a finite real sum. -/
def likelihood {G : CellGeom Cell} (D : RowData I J Cell Grp) (F : Fiber I J P)
    (RM : RouteMap G Skel) (a : Grp) (Γ : Skel) (x : State I J P) : ℝ :=
  1 + ∑ p : LabeledRoute G D a,
    ((incoming D F RM p Γ x.matching x.paths).toReal - (p.R RM x.matching Γ).toReal)
/-- Equation (7.9) (`eq:surgery-four`): conditional integral of the product of normalizer ratios. -/
def fourIntegral {G : CellGeom Cell} (D : RowData I J Cell Grp) (F : Fiber I J P)
    {a b : Grp} (p : LabeledRoute G D a) (q : LabeledRoute G D b)
    (σ : I ≃ J) (ω : I → P) : ℝ≥0∞ :=
  lmarginal (fun i => F.K i (σ i)) (p.selected ∪ q.selected)
    (fun z => F.Φ (p.selected ∪ q.selected) z *
      (F.ZS (ract σ p.perm⁻¹) p.selected z / F.ZS σ p.selected z) *
      (F.ZS (ract σ q.perm⁻¹) q.selected z / F.ZS σ q.selected z)) ω
/-- Equation (7.8) (`eq:surgery-source`): accessibility in the two source matchings. -/
def SourceAccessible {G : CellGeom Cell} (D : RowData I J Cell Grp)
    {a b : Grp} (p : LabeledRoute G D a) (q : LabeledRoute G D b) (σ : I ≃ J) : Prop :=
  (∀ i ∈ p.selected, D.A i (ract σ p.perm⁻¹ i) = true) ∧
  (∀ i ∈ q.selected, D.A i (ract σ q.perm⁻¹ i) = true)
/-- Lemma 7.8 (`lem:surgery-four`), (N1)–(N4): near rows of the first route. -/
def nearRows {G : CellGeom Cell} (D : RowData I J Cell Grp) (R : ℕ)
    {a b : Grp} (p : LabeledRoute G D a) (q : LabeledRoute G D b) : Finset I :=
  p.selected.filter fun i => ∃ v ∈ q.1.toRoute.cells, G.dist (D.anch i) v ≤ R
/-- Lemma 7.8 (`lem:surgery-four`), (N1)–(N4): far rows of the first route. -/
def farRows {G : CellGeom Cell} (D : RowData I J Cell Grp) (R : ℕ)
    {a b : Grp} (p : LabeledRoute G D a) (q : LabeledRoute G D b) : Finset I :=
  p.selected \ nearRows D R p q

end SFLean.Surgery
