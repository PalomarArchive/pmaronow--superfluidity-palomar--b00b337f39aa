module

public import Mathlib.GroupTheory.Perm.List
public import Mathlib.Data.Fintype.List
public import Mathlib.Data.Fintype.Perm
public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

/-!
# Chapter 7: shared vocabulary at one exposed fiber
Source: `06-surgery.tex`, lines 17–120 and 174–215; `05-routes.tex`, §6.1.
Layer A is finite combinatorics; Layer B uses general measurable path spaces.
Geometric and analytic laws are predicates, separate from the data records.
Routes retain a start and orientation; only the routing map's selected representative has nonzero rate.
-/

noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery

/-- Definition 7.1 (`def:surgery-system`): cell distance and face relation as data. -/
structure CellGeom (Cell : Type*) where
  /-- Definition 7.1 (`def:surgery-system`): integer cell distance d_∞. -/
  dist : Cell → Cell → ℕ
  /-- Definition 7.1 (`def:surgery-system`): the face-neighbor relation. -/
  face : Cell → Cell → Prop

/-- Definition 7.1 (`def:surgery-system`): metric and face laws used by Chapter 7. -/
def GeomLaws {Cell : Type*} (G : CellGeom Cell) : Prop :=
  (∀ x, G.dist x x = 0) ∧ (∀ x y, G.dist x y = G.dist y x) ∧
  (∀ x y z, G.dist x z ≤ G.dist x y + G.dist y z) ∧
  (∀ x y, G.face x y → G.dist x y = 1) ∧ (∀ x y, G.face x y → G.face y x) ∧
  (∀ x y, G.dist x y = 0 ↔ x = y)

/-- Lemma 7.8 (`lem:surgery-four`), Step 1: the finite cell-ball bound. -/
def BallBound {Cell : Type*} (G : CellGeom Cell) (Rint Cint : ℕ) : Prop :=
  ∀ x (s : Finset Cell), (∀ y ∈ s, G.dist x y ≤ Rint) → s.card ≤ Cint

/-- Definition 7.5 (`def:surgery-move`): simple oriented routes, without the closing cell. -/
structure Route {Cell : Type*} (G : CellGeom Cell) where
  /-- Definition 7.5 (`def:surgery-move`): oriented occurrence list, without the closing repeat. -/
  cells : List Cell
  /-- Definition 7.5 (`def:surgery-move`): intrinsic simplicity certificate. -/
  nodup : cells.Nodup
  /-- Definition 7.5 (`def:surgery-move`): intrinsic minimum length. -/
  three_le : 3 ≤ cells.length
  /-- Definition 7.5 (`def:surgery-move`): cyclic adjacency certificate. -/
  adj : ∀ k (hk : k < cells.length),
    G.face cells[k] (cells[(k + 1) % cells.length]'(Nat.mod_lt _ (by omega)))

/-- Definition 7.1 (`def:surgery-system`): one-based group labels. -/
def Group (m : ℕ) := {a : ℕ // a ∈ Finset.Icc 1 m}

/-- Definition 7.1 (`def:surgery-system`), items (2),(4),(5): row and accessibility data. -/
structure RowData (I J Cell Grp : Type*) where
  /-- Definition 7.1 (`def:surgery-system`): anchor cell of a row. -/
  anch : I → Cell
  /-- Definition 7.1 (`def:surgery-system`): group of a row. -/
  grp : I → Grp
  /-- Definition 7.1 (`def:surgery-system`): row-slot accessibility indicator. -/
  A : I → J → Bool
  /-- Definition 7.1 (`def:surgery-system`): finite active cell set. -/
  Λact : Finset Cell
  /-- Definition 7.1 (`def:surgery-system`): minimum useful-row count m_*. -/
  mstar : ℕ
  /-- Definition 7.1 (`def:surgery-system`): per-cell, per-group row budget. -/
  M : ℕ

variable {I J Cell Grp P Skel : Type*}
variable [DecidableEq Cell] [Fintype I] [DecidableEq I] [DecidableEq Grp]

/-- Definition 7.1 (`def:surgery-system`): rows per cell and per group. -/
def cellRows (D : RowData I J Cell Grp) (a : Grp) (v : Cell) : Finset I :=
  {i | D.anch i = v ∧ D.grp i = a}

/-- Definition 7.1 (`def:surgery-system`): the printed lower thresholds and row budget. -/
def RowLaws (D : RowData I J Cell Grp) : Prop :=
  4 ≤ D.mstar ∧ 1 ≤ D.M ∧ ∀ a v, (cellRows D a v).card ≤ D.M

/-- Definition 7.1 (`def:surgery-system`): accessible-row count in a cell and group. -/
def count (D : RowData I J Cell Grp) (a : Grp) (τ : I ≃ J) (v : Cell) : ℕ :=
  #{i | D.anch i = v ∧ D.grp i = a ∧ D.A i (τ i) = true}

/-- Definition 7.1 (`def:surgery-system`): the bad set, restricted to active cells. -/
def bad (D : RowData I J Cell Grp) (a : Grp) (τ : I ≃ J) : Finset Cell :=
  {v ∈ D.Λact | count D a τ v < D.mstar}

/-- Definition 7.1 (`def:surgery-system`): vulnerable threshold is exactly m_* + 2. -/
def vuln (D : RowData I J Cell Grp) (a : Grp) (τ : I ≃ J) : Finset Cell :=
  {v ∈ D.Λact | count D a τ v < D.mstar + 2}

/-- Definition 7.5 (`def:surgery-move`): labelings choose one row of the group per route cell. -/
def Labeling (D : RowData I J Cell Grp) {G : CellGeom Cell} (γ : Route G) (a : Grp) :=
  ∀ k : Fin γ.cells.length, {i : I // D.anch i = γ.cells[k] ∧ D.grp i = a}

/-- Definition 7.5 (`def:surgery-move`): finite labeling index type. -/
instance labelingFintype (D : RowData I J Cell Grp) {G : CellGeom Cell} (γ : Route G) (a : Grp) :
    Fintype (Labeling D γ a) := by unfold Labeling; infer_instance

/-- Definition 7.5 (`def:surgery-move`): selected rows in route order. -/
def Labeling.rows {D : RowData I J Cell Grp} {G : CellGeom Cell} {γ : Route G} {a : Grp}
    (ℓ : Labeling D γ a) : List I := List.ofFn fun k => (ℓ k).1

/-- Definition 7.5 (`def:surgery-move`): the cyclic permutation of the selected rows. -/
def Labeling.perm {D : RowData I J Cell Grp} {G : CellGeom Cell} {γ : Route G} {a : Grp}
    (ℓ : Labeling D γ a) : Equiv.Perm I := ℓ.rows.formPerm

/-- Definition 7.5 (`def:surgery-move`): the selected row set. -/
def Labeling.selected {D : RowData I J Cell Grp} {G : CellGeom Cell} {γ : Route G} {a : Grp}
    (ℓ : Labeling D γ a) : Finset I := ℓ.rows.toFinset

/-- Definition 7.5 (`def:surgery-move`): right action, (σπ)(i) = σ(π(i)). -/
def ract (σ : I ≃ J) (π : Equiv.Perm I) : I ≃ J := π.trans σ

/-- Lemma 7.8 (`lem:surgery-four`): reindexing bijection for a right action. -/
def ractEquiv (π : Equiv.Perm I) : (I ≃ J) ≃ (I ≃ J) where
  toFun σ := ract σ π
  invFun σ := ract σ π⁻¹
  left_inv σ := by ext i; simp [ract]
  right_inv σ := by ext i; simp [ract]

/-- Definition 7.5 (`def:surgery-move`): ordinary selection rate; a failed test contributes zero. -/
def rate {D : RowData I J Cell Grp} {G : CellGeom Cell} {γ : Route G} {a : Grp}
    (ℓ : Labeling D γ a) (τ : I ≃ J) : ℝ≥0 :=
  ∏ k, if D.A (ℓ k).1 (τ (ℓ k).1) then (count D a τ γ.cells[k] : ℝ≥0)⁻¹ else 0

/-- Definition 7.2 (`def:surgery-hypotheses`): crossed pairings may use different slots and rows. -/
def crossed (G : CellGeom Cell) (D : RowData I J Cell Grp) (i : I) (l : J) : Prop :=
  ∃ k j, (D.anch i = D.anch k ∨ G.face (D.anch i) (D.anch k)) ∧
    D.A i j = true ∧ D.A k l = true

/-- Definition 7.2 (`def:surgery-hypotheses`): routing map and skeleton occurrence lists. -/
structure RouteMap (G : CellGeom Cell) (Skel : Type*) where
  /-- Definition 7.2 (`def:surgery-hypotheses`): routing function, with none for rejection. -/
  route : Finset Cell → Skel → Option (Route G)
  /-- Definition 7.2 (`def:surgery-hypotheses`): skeleton occurrence list with multiplicity. -/
  skelCells : Skel → List Cell

/-- Definition 7.5 (`def:surgery-move`): routing indicator times the ordinary rate. -/
def selRate {D : RowData I J Cell Grp} {G : CellGeom Cell} {γ : Route G} {a : Grp}
    (RM : RouteMap G Skel) (ℓ : Labeling D γ a) (τ : I ≃ J) (Γ : Skel) : ℝ≥0∞ :=
  if RM.route (bad D a τ) Γ = some γ then (rate ℓ τ : ℝ≥0∞) else 0

/-- Definition 7.2 (`def:surgery-hypotheses`): encounter pairs count occurrences with multiplicity. -/
def encounter (G : CellGeom Cell) (R : ℕ) (p q : List Cell) : ℕ :=
  (p.flatMap fun v => q.filter fun w => G.dist v w ≤ R).length

/-- Definition 7.2 (`def:surgery-hypotheses`): rejection has no encounter cells. -/
def JR {G : CellGeom Cell} (R : ℕ) (γ γ' : Option (Route G)) : ℕ :=
  encounter G R (γ.toList.flatMap Route.cells) (γ'.toList.flatMap Route.cells)

/-- Definition 7.2 (`def:surgery-hypotheses`): distance-r neighborhood as a set of cells. -/
def neighborhood (G : CellGeom Cell) (r : ℕ) (γ : Option (Route G)) : Set Cell :=
  {v | ∃ w ∈ γ.toList.flatMap Route.cells, G.dist v w ≤ r}

/-- Definition 7.2 (`def:surgery-hypotheses`): the range-R_c graph on a finite field. -/
def fieldGraph (G : CellGeom Cell) (Rc : ℕ) (V : Finset Cell) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ((0 < G.dist x y ∧ G.dist x y ≤ Rc) ∧
    (0 < G.dist y x ∧ G.dist y x ≤ Rc))
  symm := ⟨by rintro x y ⟨h, hxy, hyx⟩; exact ⟨h.symm, hyx, hxy⟩⟩
  loopless := ⟨by intro x h; exact h.1 rfl⟩

/-- Definition 7.2 (`def:surgery-hypotheses`): cells in components approached by both skeletons.
Reading: finite graph reachability gives the concrete component definition. -/
def Astar {G : CellGeom Cell} (RM : RouteMap G Skel) (Rc : ℕ)
    (V : Finset Cell) (Γ Γ' : Skel) : ℕ :=
  (V.filter fun v => ∃ hv : v ∈ V,
    (∃ w : V, (fieldGraph G Rc V).Reachable ⟨v,hv⟩ w ∧
      ∃ z ∈ RM.skelCells Γ, G.dist w z ≤ Rc) ∧
    (∃ w : V, (fieldGraph G Rc V).Reachable ⟨v,hv⟩ w ∧
      ∃ z ∈ RM.skelCells Γ', G.dist w z ≤ Rc)).card

/-- Definition 7.2 (`def:surgery-hypotheses`): the finite list of mutually compatible route pairs. -/
def routeList {G : CellGeom Cell} (RM : RouteMap G Skel) (V B₀ : Finset Cell)
    (Γ Γ' : Skel) : Finset (Option (Route G) × Option (Route G)) :=
  ((V.powerset ×ˢ V.powerset).filter fun B =>
    (↑(symmDiff B.1 B₀) : Set Cell) ⊆ neighborhood G 1 (RM.route B.2 Γ') ∧
    (↑(symmDiff B.2 B₀) : Set Cell) ⊆ neighborhood G 1 (RM.route B.1 Γ)).image
      (fun B => (RM.route B.1 Γ, RM.route B.2 Γ'))

/-- Definition 7.2 (`def:surgery-hypotheses`), (H5)(a): avoidance and active-cell containment. -/
def H5a (D : RowData I J Cell Grp) {G : CellGeom Cell} (RM : RouteMap G Skel) : Prop :=
  ∀ B : Finset Cell, B ⊆ D.Λact → ∀ Γ γ,
    RM.route B Γ = some γ → ∀ v ∈ γ.cells, v ∈ D.Λact ∧ v ∉ B

/-- Definition 7.2 (`def:surgery-hypotheses`), (H5)(c): all three deterministic clauses. -/
def H5c {G : CellGeom Cell} (RM : RouteMap G Skel) (R Rc : ℕ) (Cch : ℝ)
    (Γ Γ' : Skel) (V B₀ : Finset Cell) : Prop :=
  (routeList RM V B₀ Γ Γ').card ≤ 4 ^ Astar RM Rc V Γ Γ' ∧
  (Astar RM Rc V Γ Γ' = 0 → ∀ (γ γ' : Option (Route G)) (B₁ B₂ : Finset Cell),
    B₁ ⊆ V → B₂ ⊆ V →
    (↑(symmDiff B₁ B₀) : Set Cell) ⊆ neighborhood G 1 γ' →
    (↑(symmDiff B₂ B₀) : Set Cell) ⊆ neighborhood G 1 γ →
    (RM.route B₁ Γ = γ ∧ RM.route B₂ Γ' = γ' ↔
      RM.route B₀ Γ = γ ∧ RM.route B₀ Γ' = γ')) ∧
  (∀ B₁ B₂, B₁ ⊆ V → B₂ ⊆ V →
    (JR R (RM.route B₁ Γ) (RM.route B₂ Γ') : ℝ) ≤
      encounter G R (RM.skelCells Γ) (RM.skelCells Γ') + Cch * Astar RM Rc V Γ Γ')

/-- Definition 7.1 (`def:surgery-system`): path measures, permitted sets and check sets as data. -/
structure Fiber (I J P : Type*) [MeasurableSpace P] where
  /-- Definition 7.1 (`def:surgery-system`): unnormalized row-slot path measure K_ij. -/
  K : I → J → Measure P
  /-- Definition 7.1 (`def:surgery-system`): individually permitted paths P_ij. -/
  permitted : I → J → Set P
  /-- Definition 7.1 (`def:surgery-system`): pairs of paths passing h_ik. -/
  ok : I → I → Set (P × P)

variable [MeasurableSpace P]

/-- Definition 7.1 (`def:surgery-system`): analytic laws of the fiber, separate from its data. -/
def FiberLaws (F : Fiber I J P) : Prop :=
  (∀ i j, IsFiniteMeasure (F.K i j)) ∧
  (∀ i j, MeasurableSet (F.permitted i j)) ∧
  (∀ i j, F.K i j (F.permitted i j)ᶜ = 0) ∧
  (∀ i k, MeasurableSet (F.ok i k)) ∧
  (∀ i k ω ω', (ω,ω') ∈ F.ok i k ↔ (ω',ω) ∈ F.ok k i)

namespace Fiber
/-- Equation (7.2) (`eq:surgery-conditional`): checks of pairs meeting S. -/
def passSet (F : Fiber I J P) (S : Finset I) : Set (I → P) :=
  {ω | ∀ i ∈ S, ∀ k, k ≠ i → (ω i, ω k) ∈ F.ok i k}
/-- Equation (7.2) (`eq:surgery-conditional`): the check indicator Φ_S. -/
def Φ (F : Fiber I J P) (S : Finset I) : (I → P) → ℝ≥0∞ := (F.passSet S).indicator 1
/-- Equation (7.3) (`eq:surgery-split`): checks internal to a set. -/
def passIn (F : Fiber I J P) (T : Finset I) : Set (I → P) :=
  {ω | ∀ i ∈ T, ∀ k ∈ T, k ≠ i → (ω i, ω k) ∈ F.ok i k}
/-- Equation (7.3) (`eq:surgery-split`): internal-check indicator. -/
def Φin (F : Fiber I J P) (T : Finset I) : (I → P) → ℝ≥0∞ := (F.passIn T).indicator 1
/-- Equation (7.1) (`eq:surgery-measure`): the product reference measure for a matching. -/
def pathMeasure (F : Fiber I J P) (τ : I ≃ J) : Measure (I → P) := Measure.pi fun i => F.K i (τ i)
/-- Equation (7.2) (`eq:surgery-conditional`): Z_S as a full-configuration marginal. -/
def ZS (F : Fiber I J P) (τ : I ≃ J) (S : Finset I) : (I → P) → ℝ≥0∞ :=
  lmarginal (fun i => F.K i (τ i)) S (F.Φ S)
/-- Equation (7.1) (`eq:surgery-measure`): the matching's unnormalized interacting measure. -/
def M (F : Fiber I J P) (τ : I ≃ J) : Measure (I → P) :=
  (F.pathMeasure τ).withDensity (F.Φ univ)
/-- Equation (7.1) (`eq:surgery-measure`): the matching partition function. -/
def Z (F : Fiber I J P) (τ : I ≃ J) : ℝ≥0∞ := ∫⁻ ω, F.Φ univ ω ∂F.pathMeasure τ
/-- Equation (7.1) (`eq:surgery-measure`): total partition function. -/
def Ξ [Fintype J] [DecidableEq J] (F : Fiber I J P) : ℝ≥0∞ := ∑ τ : I ≃ J, F.Z τ
end Fiber

/-- Definition 7.1 (`def:surgery-system`): one state at a fixed exposed datum. -/
structure State (I J P : Type*) where
  /-- Definition 7.1 (`def:surgery-system`): current bijective row-slot matching σ. -/
  matching : I ≃ J
  /-- Definition 7.1 (`def:surgery-system`): full path configuration ω. -/
  paths : I → P

/-- Definition 7.1 (`def:surgery-system`): discrete matching and product-path measurable structure. -/
instance stateMeasurableSpace : MeasurableSpace (State I J P) :=
  MeasurableSpace.comap (fun x => (x.matching, x.paths))
    (@MeasurableSpace.prod (I ≃ J) (I → P) ⊤ inferInstance)

/-- Definition 7.1 (`def:surgery-system`): the named law μ_E, with normalization explicit. -/
def Fiber.μE [Fintype J] [DecidableEq J] (F : Fiber I J P) : Measure (State I J P) :=
  (F.Ξ)⁻¹ • ∑ τ : I ≃ J, (F.M τ).map (fun ω => State.mk τ ω)

/-- Definition 7.2 (`def:surgery-hypotheses`), (H1) at the fixed fiber. -/
def H1at (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P) (Rint : ℕ) : Prop :=
  ∀ i k, i ≠ k → Rint < G.dist (D.anch i) (D.anch k) → F.ok i k = Set.univ
/-- Definition 7.2 (`def:surgery-hypotheses`), (H2) at the fixed fiber. -/
def H2at (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P) (zm zp : ℝ≥0) : Prop :=
  ∀ i l, crossed G D i l → (zm : ℝ≥0∞) ≤ F.K i l Set.univ ∧ F.K i l Set.univ ≤ zp
/-- Definition 7.2 (`def:surgery-hypotheses`), (H3): opponents are individually permitted for τ. -/
def H3at (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P) (ηg : ℝ≥0) : Prop :=
  ∀ (τ : I ≃ J) i, crossed G D i (τ i) → ∀ T : Finset I, i ∉ T → ∀ ω : I → P,
    (∀ k ∈ T, ω k ∈ F.permitted k (τ k)) →
    ((1 - ηg : ℝ≥0) : ℝ≥0∞) * F.K i (τ i) Set.univ ≤
      F.K i (τ i) {x | ∀ k ∈ T, (x,ω k) ∈ F.ok i k}
/-- Definition 7.2 (`def:surgery-hypotheses`), (H3₁): an opponent may belong to any group. -/
def H31at (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P) (η1 : ℝ≥0) : Prop :=
  ∀ (τ : I ≃ J) i, crossed G D i (τ i) → ∀ k, k ≠ i → ∀ ωk ∈ F.permitted k (τ k),
    F.K i (τ i) {x | (x,ωk) ∉ F.ok i k} ≤ (η1 : ℝ≥0∞) * F.K i (τ i) Set.univ

end SFLean.Surgery
