module

public import SFLean.Statements.Surgery.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-!
# Chapter 7: finite indices and four-term functions
Source: `06-surgery.tex`, lines 174–215 and 417–481.
Finite route indices use lists of active cells; distinct starts remain distinct indices.
A selected route fixes its start, so duplicate rotations have zero selection indicator.
-/
noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery
variable {I J Cell Grp P Skel : Type*}
variable [Fintype I] [DecidableEq I] [DecidableEq Cell] [DecidableEq Grp]

/-- Definition 7.5 (`def:surgery-move`): the intrinsic simple-cycle predicate on occurrence lists. -/
def IsRouteCells (G : CellGeom Cell) (l : List Cell) : Prop :=
  l.Nodup ∧ 3 ≤ l.length ∧ ∀ k (hk : k < l.length),
    G.face l[k] (l[(k+1) % l.length]'(Nat.mod_lt _ (by omega)))

/-- Definition 7.5 (`def:surgery-move`): finite indices for routes in the active set. -/
def ActiveRoute (G : CellGeom Cell) (D : RowData I J Cell Grp) :=
  {l : {l : List {v : Cell // v ∈ D.Λact} // l.Nodup} //
    IsRouteCells G (l.1.map Subtype.val)}

/-- Definition 7.5 (`def:surgery-move`): all active route indices form a finite type. -/
instance activeRouteFintype (G : CellGeom Cell) (D : RowData I J Cell Grp) : Fintype (ActiveRoute G D) := by
  unfold ActiveRoute
  infer_instance

/-- Definition 7.5 (`def:surgery-move`): forget the active-cell certificates. -/
def ActiveRoute.toRoute {G : CellGeom Cell} {D : RowData I J Cell Grp}
    (γ : ActiveRoute G D) : Route G :=
  ⟨γ.1.1.map Subtype.val, γ.2.1, γ.2.2.1, γ.2.2.2⟩

/-- Definition 7.5 (`def:surgery-move`): Π_E^(a) is indexed by route-labeling pairs. -/
def LabeledRoute (G : CellGeom Cell) (D : RowData I J Cell Grp) (a : Grp) :=
  Σ γ : ActiveRoute G D, Labeling D γ.toRoute a

/-- Definition 7.5 (`def:surgery-move`): all route-labeling pairs of a group form a finite type. -/
instance labeledRouteFintype (G : CellGeom Cell) (D : RowData I J Cell Grp) (a : Grp) :
    Fintype (LabeledRoute G D a) := by unfold LabeledRoute; infer_instance

/-- Definition 7.5 (`def:surgery-move`): permutation of a route-labeling pair. -/
def LabeledRoute.perm {G : CellGeom Cell} {D : RowData I J Cell Grp} {a : Grp}
    (p : LabeledRoute G D a) : Equiv.Perm I := p.2.perm

/-- Definition 7.5 (`def:surgery-move`): selected rows of a route-labeling pair. -/
def LabeledRoute.selected {G : CellGeom Cell} {D : RowData I J Cell Grp} {a : Grp}
    (p : LabeledRoute G D a) : Finset I := p.2.selected

/-- Definition 7.5 (`def:surgery-move`): selected rate indexed by Π_E^(a). -/
def LabeledRoute.R {G : CellGeom Cell} {D : RowData I J Cell Grp} {a : Grp}
    (p : LabeledRoute G D a) (RM : RouteMap G Skel) (τ : I ≃ J) (Γ : Skel) : ℝ≥0∞ :=
  selRate RM p.2 τ Γ

/-- Lemma 7.8 (`lem:surgery-four`): geometric, mass and insertion parameters as data. -/
structure ComparisonData where
  /-- Definition 7.2 (`def:surgery-hypotheses`): interaction radius. -/
  Rint : ℕ
  /-- Definition 7.2 (`def:surgery-hypotheses`): cell-ball budget. -/
  Cint : ℕ
  /-- Definition 7.2 (`def:surgery-hypotheses`): encounter radius. -/
  R : ℕ
  /-- Definition 7.2 (`def:surgery-hypotheses`): component radius. -/
  Rc : ℕ
  /-- Definition 7.2 (`def:surgery-hypotheses`): lower crossed mass. -/
  zlo : ℝ≥0
  /-- Definition 7.2 (`def:surgery-hypotheses`): upper crossed mass. -/
  zhi : ℝ≥0
  /-- Definition 7.2 (`def:surgery-hypotheses`): global insertion error. -/
  ηglob : ℝ≥0
  /-- Definition 7.2 (`def:surgery-hypotheses`): single-opponent insertion error. -/
  η1 : ℝ≥0

/-- Definition 7.2 (`def:surgery-hypotheses`): η_loc = 4 C_int η_1. -/
def ComparisonData.ηloc (p : ComparisonData) : ℝ≥0 := 4 * p.Cint * p.η1
/-- Lemma 7.8 (`lem:surgery-four`): G = (2 z_+ / z_-)³; z_- > 0 is in MassParameters. -/
def ComparisonData.G (p : ComparisonData) : ℝ := (2 * (p.zhi : ℝ) / p.zlo) ^ 3
/-- Definition 7.2 (`def:surgery-hypotheses`): ranges of the mass and global insertion constants. -/
def MassParameters (p : ComparisonData) : Prop :=
  0 < p.zlo ∧ p.zlo ≤ p.zhi ∧ p.ηglob ≤ 1/2
/-- Lemma 7.8 (`lem:surgery-four`): comparison radius and local error ranges. -/
def ComparisonParameters (p : ComparisonData) : Prop :=
  max p.Rint 1 ≤ p.R ∧ p.ηloc ≤ 1/2

/-- Lemma 7.12 (`lem:surgery-labels`), (7.17): C₁(G,lam). -/
def C1 (G lam : ℝ) : ℝ := 3 + 8 * G * lam ^ 2
/-- Lemma 7.12 (`lem:surgery-labels`), (7.17): ε, with m_* ≥ 4 supplied by RowLaws. -/
def epsilon (mstar : ℕ) (G lam η : ℝ) : ℝ := C1 G lam / mstar + 8 * η
/-- Lemma 7.13 (`lem:surgery-cross`): F(J); its base is positive when η ≤ 1/2. -/
def encounterLoss (η : ℝ) (J : ℕ) : ℝ := ((1 - η) ^ (4 * J))⁻¹
/-- Lemma 7.13 (`lem:surgery-cross`), part (4): θ_×. -/
def thetaCross (κ Cch : ℝ) : ℝ := min (κ/2) (1 / max 1 Cch)
/-- Lemma 7.13 (`lem:surgery-cross`), part (4): c_×. -/
def cCross (κ Cch : ℝ) : ℝ := thetaCross κ Cch * Cch
/-- Theorem 7.14 (`thm:surgery`), Step 6: ε₀. -/
def epsilon0 (εmax crec : ℝ) : ℝ := min εmax crec
/-- Theorem 7.14 (`thm:surgery`), Step 6: multiplier; positivity is explicit in the conclusions. -/
def sameGroupFactor (εmax crec : ℝ) : ℝ := 2 / (1 - Real.exp (-2 * epsilon0 εmax crec))

/-- Lemma 7.11 (`lem:surgery-fields`): the conjugated permutation, with the printed order. -/
def conjugate (π π' : Equiv.Perm I) : Equiv.Perm I := π' * π * π'⁻¹

/-- Equation (7.16) (`eq:surgery-terms`): the four route-indicator propositions. -/
def indicatorII {G : CellGeom Cell} (D : RowData I J Cell Grp) (RM : RouteMap G Skel)
    {a b : Grp} {γ γ' : Route G} (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' b)
    (σ : I ≃ J) (Γ Γ' : Skel) : Prop :=
  RM.route (bad D a (ract σ ℓ'.perm)) Γ = some γ ∧
  RM.route (bad D b (ract σ (conjugate ℓ.perm ℓ'.perm))) Γ' = some γ'
/-- Equation (7.16) (`eq:surgery-terms`): incoming-outgoing route indicators. -/
def indicatorIO {G : CellGeom Cell} (D : RowData I J Cell Grp) (RM : RouteMap G Skel)
    {a b : Grp} {γ γ' : Route G} (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' b)
    (σ : I ≃ J) (Γ Γ' : Skel) : Prop :=
  RM.route (bad D a σ) Γ = some γ ∧ RM.route (bad D b (ract σ ℓ.perm)) Γ' = some γ'
/-- Equation (7.16) (`eq:surgery-terms`): outgoing-incoming route indicators. -/
def indicatorOI {G : CellGeom Cell} (D : RowData I J Cell Grp) (RM : RouteMap G Skel)
    {a b : Grp} {γ γ' : Route G} (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' b)
    (σ : I ≃ J) (Γ Γ' : Skel) : Prop :=
  RM.route (bad D a (ract σ ℓ'.perm)) Γ = some γ ∧ RM.route (bad D b σ) Γ' = some γ'
/-- Equation (7.16) (`eq:surgery-terms`): outgoing-outgoing route indicators. -/
def indicatorOO {G : CellGeom Cell} (D : RowData I J Cell Grp) (RM : RouteMap G Skel)
    {a b : Grp} {γ γ' : Route G} (_ℓ : Labeling D γ a) (_ℓ' : Labeling D γ' b)
    (σ : I ≃ J) (Γ Γ' : Skel) : Prop :=
  RM.route (bad D a σ) Γ = some γ ∧ RM.route (bad D b σ) Γ' = some γ'

/-- Equation (7.16) (`eq:surgery-terms`): T^ii as a finite real-valued function. -/
def termII {G : CellGeom Cell} (D : RowData I J Cell Grp) (RM : RouteMap G Skel)
    (R : ℕ) (Gcost η : ℝ) {a b : Grp} {γ γ' : Route G}
    (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' b) (σ : I ≃ J) (Γ Γ' : Skel) : ℝ :=
  if indicatorII D RM ℓ ℓ' σ Γ Γ' then
    Gcost ^ (ℓ.selected ∩ ℓ'.selected).card * encounterLoss η (JR R (some γ) (some γ')) *
      (rate ℓ (ract σ ℓ'.perm) : ℝ) * (rate ℓ' (ract σ (conjugate ℓ.perm ℓ'.perm)) : ℝ)
  else 0
/-- Equation (7.16) (`eq:surgery-terms`): T^io. -/
def termIO {G : CellGeom Cell} (D : RowData I J Cell Grp) (RM : RouteMap G Skel)
    {a b : Grp} {γ γ' : Route G} (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' b)
    (σ : I ≃ J) (Γ Γ' : Skel) : ℝ :=
  if indicatorIO D RM ℓ ℓ' σ Γ Γ' then
    (rate ℓ σ : ℝ) * (rate ℓ' (ract σ ℓ.perm) : ℝ) else 0
/-- Equation (7.16) (`eq:surgery-terms`): T^oi. -/
def termOI {G : CellGeom Cell} (D : RowData I J Cell Grp) (RM : RouteMap G Skel)
    {a b : Grp} {γ γ' : Route G} (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' b)
    (σ : I ≃ J) (Γ Γ' : Skel) : ℝ :=
  if indicatorOI D RM ℓ ℓ' σ Γ Γ' then
    (rate ℓ (ract σ ℓ'.perm) : ℝ) * (rate ℓ' σ : ℝ) else 0
/-- Equation (7.16) (`eq:surgery-terms`): T^oo. -/
def termOO {G : CellGeom Cell} (D : RowData I J Cell Grp) (RM : RouteMap G Skel)
    {a b : Grp} {γ γ' : Route G} (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' b)
    (σ : I ≃ J) (Γ Γ' : Skel) : ℝ :=
  if indicatorOO D RM ℓ ℓ' σ Γ Γ' then (rate ℓ σ : ℝ) * (rate ℓ' σ : ℝ) else 0

/-- Theorem 7.14 (`thm:surgery`), Step 2: signed label sum for a fixed route pair. -/
def routeSigma {G : CellGeom Cell} (D : RowData I J Cell Grp) (RM : RouteMap G Skel)
    (R : ℕ) (Gcost η : ℝ) (a : Grp) (γ γ' : Route G)
    (σ : I ≃ J) (Γ Γ' : Skel) : ℝ :=
  ∑ ℓ : Labeling D γ a, ∑ ℓ' : Labeling D γ' a,
    (termII D RM R Gcost η ℓ ℓ' σ Γ Γ' - termIO D RM ℓ ℓ' σ Γ Γ' -
      termOI D RM ℓ ℓ' σ Γ Γ' + termOO D RM ℓ ℓ' σ Γ Γ')

/-- Lemma 7.13 (`lem:surgery-cross`), part (3): the cross-group encounter envelope X_ab. -/
def Xab {G : CellGeom Cell} (D : RowData I J Cell Grp) (RM : RouteMap G Skel)
    (R Rc : ℕ) (Cch : ℝ) (a b : Grp) (σ : I ≃ J) (Γ Γ' : Skel) : ℝ :=
  encounter G R (RM.skelCells Γ) (RM.skelCells Γ') +
    Cch * Astar RM Rc (bad D a σ ∪ bad D b σ) Γ Γ'

end SFLean.Surgery
