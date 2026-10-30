module

public import SFLean.Statements.Surgery.LabelDefs

@[expose] public section

/-!
# Chapter 7: deterministic statements
Source: `06-surgery.tex`, Lemmas 7.4, 7.9(1),(2), 7.11, 7.12 and 7.13(1).
No path-space properties are hidden in these contracts.
-/
noncomputable section
open Finset
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery
variable {I J Cell Grp Skel : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp]

/-- Definition 7.5 (`def:surgery-move`): API proved by the route probe. -/
def LabelingApiStatement (G : CellGeom Cell) (D : RowData I J Cell Grp) : Prop :=
  ∀ (γ : Route G) (a : Grp) (ℓ : Labeling D γ a),
    ℓ.rows.Nodup ∧
    (∀ k : Fin γ.cells.length,
      ℓ.perm (ℓ k).1 = (ℓ ⟨(k+1) % γ.cells.length, Nat.mod_lt _ (Fin.pos k)⟩).1) ∧
    (∀ i, i ∉ ℓ.rows → ℓ.perm i = i)
/-- Lemma 7.8 (`lem:surgery-four`): the three-variable reindexing in its consequence. -/
def ReindexFourStatement (I J : Type*) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] : Prop :=
  ∀ (π π' : Equiv.Perm I) (f : (I ≃ J) → (I ≃ J) → (I ≃ J) → ℝ≥0∞),
    ∑ σ : I ≃ J, f (ract σ (π⁻¹ * π'⁻¹)) (ract σ π⁻¹) (ract σ π'⁻¹) =
      ∑ τ : I ≃ J, f τ (ract τ π') (ract τ (conjugate π π'))
/-- Definition 7.5 (`def:surgery-move`): finite route indexing covers each active route exactly once. -/
def ActiveRouteIndexStatement (G : CellGeom Cell) (D : RowData I J Cell Grp) : Prop :=
  Function.Injective (ActiveRoute.toRoute (G := G) (D := D)) ∧
  (∀ γ : Route G, (∀ v ∈ γ.cells, v ∈ D.Λact) → ∃ γ₀ : ActiveRoute G D, γ₀.toRoute = γ) ∧
  (∀ (a : Grp) (γ : Route G) (ℓ : Labeling D γ a), ℓ.perm.support = ℓ.selected)
/-- Definition 7.5 (`def:surgery-move`): the probe's unit sum over labelings of an accessible route. -/
def RateNormalizationStatement (G : CellGeom Cell) (D : RowData I J Cell Grp) : Prop :=
  ∀ (γ : Route G) (a : Grp) (τ : I ≃ J),
    (∀ k : Fin γ.cells.length, 0 < count D a τ γ.cells[k]) →
    ∑ ℓ : Labeling D γ a, rate ℓ τ = 1
/-- Definition 7.5 (`def:surgery-move`): outgoing selected mass is the acceptance indicator. -/
def OutgoingMassStatement (G : CellGeom Cell) (D : RowData I J Cell Grp) (RM : RouteMap G Skel) : Prop :=
  RowLaws D → H5a D RM → ∀ (a : Grp) (τ : I ≃ J) (Γ : Skel),
    (∑ p : LabeledRoute G D a, p.R RM τ Γ) = if RM.route (bad D a τ) Γ = none then 0 else 1

/-- Lemma 7.4 (`lem:surgery-sectors`), both combinatorial crossed-pairing conclusions.
Formalized for labeled routes whose selected rows lie in one group (the only case used in Theorem 7.14); the paper states it for all π, π′ ∈ Π_E. -/
def SectorsCombinatorialStatement (G : CellGeom Cell) (D : RowData I J Cell Grp) : Prop :=
  GeomLaws G → (∀ (a : Grp) (p : LabeledRoute G D a) (σ : I ≃ J),
    (∀ i ∈ p.selected, D.A i (σ i) = true) →
    ∀ i ∈ p.selected, crossed G D i (σ i) ∧ crossed G D i (ract σ p.perm i)) ∧
  (∀ (a b : Grp) (p : LabeledRoute G D a) (q : LabeledRoute G D b) (σ : I ≃ J),
    (∀ i ∈ p.selected, D.A i (ract σ p.perm⁻¹ i) = true) →
    (∀ i ∈ q.selected, D.A i (ract σ q.perm⁻¹ i) = true) →
    ∀ i ∈ p.selected ∪ q.selected,
      crossed G D i (σ i) ∧ crossed G D i (ract σ p.perm⁻¹ i) ∧
      crossed G D i (ract σ q.perm⁻¹ i) ∧ crossed G D i (ract σ (p.perm⁻¹ * q.perm⁻¹) i))

/-- Lemma 7.9 (`lem:surgery-exact`), parts (1),(2), without the check conclusion. -/
def ExactCombinatorialStatement (G : CellGeom Cell) (D : RowData I J Cell Grp) : Prop :=
  GeomLaws G → ∀ (R : ℕ), 1 ≤ R → ∀ (a b : Grp)
    (p : LabeledRoute G D a) (q : LabeledRoute G D b),
    JR R (some p.1.toRoute) (some q.1.toRoute) = 0 →
    Disjoint p.selected q.selected ∧ p.perm * q.perm = q.perm * p.perm ∧
    conjugate p.perm q.perm = p.perm ∧
    ∀ σ : I ≃ J, rate p.2 (ract σ q.perm) = rate p.2 σ ∧ rate q.2 (ract σ p.perm) = rate q.2 σ

/-- Lemma 7.13 (`lem:surgery-cross`), part (1), as identities of matching functions. -/
def LemSurgeryCrossPart1Statement (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (RM : RouteMap G Skel) : Prop :=
  ∀ (a b : Grp), a ≠ b → ∀ (p : LabeledRoute G D a) (q : LabeledRoute G D b),
    Disjoint p.selected q.selected ∧ p.perm * q.perm = q.perm * p.perm ∧
    ∀ (σ : I ≃ J),
      (∀ v, count D a (ract σ q.perm) v = count D a σ v) ∧
      bad D a (ract σ q.perm) = bad D a σ ∧ vuln D a (ract σ q.perm) = vuln D a σ ∧
      (∀ Γ, p.R RM (ract σ q.perm) Γ = p.R RM σ Γ) ∧
      (∀ v, count D b (ract σ p.perm) v = count D b σ v) ∧
      bad D b (ract σ p.perm) = bad D b σ ∧ vuln D b (ract σ p.perm) = vuln D b σ ∧
      (∀ Γ, q.R RM (ract σ p.perm) Γ = q.R RM σ Γ)

/-- Lemma 7.11 (`lem:surgery-fields`), as printed, including the two-row budget and all changes. -/
def LemSurgeryFieldsStatement (G : CellGeom Cell) (D : RowData I J Cell Grp) : Prop :=
  GeomLaws G → ∀ (a : Grp) (p q : LabeledRoute G D a) (σ : I ≃ J),
    (conjugate p.perm q.perm).support = p.selected.image q.perm ∧
    (∀ τ ∈ ({ract σ p.perm, ract σ q.perm, ract σ (conjugate p.perm q.perm)} : Finset (I ≃ J)),
      (∀ v, #{i | D.anch i = v ∧ τ i ≠ σ i} ≤ 2) ∧
      (∀ i, τ i ≠ σ i → D.grp i = a) ∧
      (∀ v, |(count D a τ v : ℤ) - (count D a σ v : ℤ)| ≤ 2) ∧
      bad D a τ ⊆ vuln D a σ) ∧
    (↑(symmDiff (bad D a (ract σ p.perm)) (bad D a σ)) : Set Cell) ⊆ p.1.toRoute.cells.toFinset ∧
    (↑(symmDiff (bad D a (ract σ q.perm)) (bad D a σ)) : Set Cell) ⊆ q.1.toRoute.cells.toFinset ∧
    (↑(symmDiff (bad D a (ract σ (conjugate p.perm q.perm))) (bad D a σ)) : Set Cell) ⊆
      neighborhood G 1 (some p.1.toRoute)

/-- Lemma 7.12 (`lem:surgery-labels`), pointwise relaxed-test bound in its proof. -/
def RelaxedTestsStatement (G : CellGeom Cell) (D : RowData I J Cell Grp) (RM : RouteMap G Skel) : Prop :=
  GeomLaws G → RowLaws D → H5a D RM → ∀ (R : ℕ) (Gcost lam η : ℝ),
    1 ≤ R → 1 ≤ Gcost → 1 ≤ lam → 0 ≤ η → η ≤ 1/2 → (D.M : ℝ) ≤ lam * D.mstar →
    ∀ (a : Grp) (γ γ' : Route G) (σ : I ≃ J) (Γ Γ' : Skel),
    (∃ (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' a), indicatorII D RM ℓ ℓ' σ Γ Γ') →
    (∀ v ∈ γ.cells.toFinset ∪ γ'.cells.toFinset, (D.mstar : ℝ)/2 ≤ count D a σ v) ∧
    ∀ (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' a),
      termII D RM R Gcost η ℓ ℓ' σ Γ Γ' ≤
        Gcost ^ (sharedCells D ℓ ℓ').card * encounterLoss η (JR R (some γ) (some γ')) *
          Real.exp (3 * (JR R (some γ) (some γ') : ℝ) / D.mstar) *
          relaxedFirst D ℓ ℓ' σ * relaxedSecond D ℓ ℓ' σ

/-- Lemma 7.12 (`lem:surgery-labels`): factorization and summation over shared cells. -/
def SharedCellSumStatement (G : CellGeom Cell) (D : RowData I J Cell Grp) (RM : RouteMap G Skel) : Prop :=
  GeomLaws G → RowLaws D → H5a D RM → ∀ (R : ℕ) (Gcost lam η : ℝ),
    1 ≤ R → 1 ≤ Gcost → 1 ≤ lam → 0 ≤ η → η ≤ 1/2 → (D.M : ℝ) ≤ lam * D.mstar →
    ∀ (a : Grp) (γ γ' : Route G) (σ : I ≃ J) (Γ Γ' : Skel),
    (∑ ℓ : Labeling D γ a, ∑ ℓ' : Labeling D γ' a, termII D RM R Gcost η ℓ ℓ' σ Γ Γ') ≤
      (if ∃ (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' a), indicatorII D RM ℓ ℓ' σ Γ Γ'
       then Real.exp (epsilon D.mstar Gcost lam η * JR R (some γ) (some γ')) else 0) ∧
    (∑ ℓ : Labeling D γ a, ∑ ℓ' : Labeling D γ' a, termOO D RM ℓ ℓ' σ Γ Γ') =
      (if ∃ (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' a), indicatorOO D RM ℓ ℓ' σ Γ Γ' then 1 else 0)

/-- Lemma 7.12 (`lem:surgery-labels`), (7.18), as printed.
The existential indicator implements the maximum, including the empty-labeling convention. -/
def LemSurgeryLabelsStatement (G : CellGeom Cell) (D : RowData I J Cell Grp) (RM : RouteMap G Skel) : Prop :=
  GeomLaws G → RowLaws D → H5a D RM → ∀ (R : ℕ) (Gcost lam η : ℝ),
    1 ≤ R → 1 ≤ Gcost → 1 ≤ lam → 0 ≤ η → η ≤ 1/2 → (D.M : ℝ) ≤ lam * D.mstar →
    ∀ (a : Grp) (γ γ' : Route G) (σ : I ≃ J) (Γ Γ' : Skel),
    (∑ ℓ : Labeling D γ a, ∑ ℓ' : Labeling D γ' a,
      (termII D RM R Gcost η ℓ ℓ' σ Γ Γ' + termOO D RM ℓ ℓ' σ Γ Γ')) ≤
    2 * Real.exp (epsilon D.mstar Gcost lam η * JR R (some γ) (some γ')) *
      (if (∃ (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' a), indicatorII D RM ℓ ℓ' σ Γ Γ') ∨
          (∃ (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' a), indicatorOO D RM ℓ ℓ' σ Γ Γ') then 1 else 0)

/-- Theorem 7.14 (`thm:surgery`), Step 3: list membership and equality of all four indicators. -/
def IndicatorStabilityStatement (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (RM : RouteMap G Skel) : Prop :=
  GeomLaws G → ∀ (R Rc : ℕ) (Cch : ℝ) (a : Grp) (σ : I ≃ J) (Γ Γ' : Skel),
    H5c RM R Rc Cch Γ Γ' (vuln D a σ) (bad D a σ) →
    ∀ (p q : LabeledRoute G D a),
      ((indicatorII D RM p.2 q.2 σ Γ Γ' ∨ indicatorIO D RM p.2 q.2 σ Γ Γ' ∨
        indicatorOI D RM p.2 q.2 σ Γ Γ' ∨ indicatorOO D RM p.2 q.2 σ Γ Γ') →
        (some p.1.toRoute, some q.1.toRoute) ∈ routeList RM (vuln D a σ) (bad D a σ) Γ Γ') ∧
      (Astar RM Rc (vuln D a σ) Γ Γ' = 0 →
        (indicatorII D RM p.2 q.2 σ Γ Γ' ↔ indicatorOO D RM p.2 q.2 σ Γ Γ') ∧
        (indicatorIO D RM p.2 q.2 σ Γ Γ' ↔ indicatorOO D RM p.2 q.2 σ Γ Γ') ∧
        (indicatorOI D RM p.2 q.2 σ Γ Γ' ↔ indicatorOO D RM p.2 q.2 σ Γ Γ'))

end SFLean.Surgery
