module

public import SFLean.Statements.Surgery.Results
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.WithDensity

@[expose] public section

/-!
# Chapter 7: optional concrete-lattice and kernel bridges
Source: `06-surgery.tex`, Lemma 7.8 Step 1 and Definition 7.5 / Lemma 7.6.
These nodes expose interfaces; they are not assumed in the fixed-fiber algebra assembly.
-/
noncomputable section
open MeasureTheory Finset
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery

/-- Lemma 7.8 (`lem:surgery-four`), Step 1: maximum distance on the integer cell lattice. -/
def intCellGeom : CellGeom (Fin 3 → ℤ) where
  dist x y := Finset.univ.sup fun k => (x k - y k).natAbs
  face x y := ∃ k : Fin 3, (x k - y k).natAbs = 1 ∧ ∀ l, l ≠ k → x l = y l
/-- Lemma 7.8 (`lem:surgery-four`), Step 1: periodic maximum distance on the torus cell lattice. -/
def torusCellGeom (K : ℕ) : CellGeom (Fin 3 → ZMod K) where
  dist x y := Finset.univ.sup fun k => (x k - y k).valMinAbs.natAbs
  face x y := ∃ k : Fin 3, ((x k - y k = 1) ∨ (x k - y k = -1)) ∧
    ∀ l, l ≠ k → x l = y l
/-- Lemma 7.8 (`lem:surgery-four`), Step 1: both concrete lattice-ball estimates.
K ≥ 3 excludes the degenerate self-neighbor torus. -/
def LatticeBallStatement : Prop :=
  GeomLaws intCellGeom ∧ (∀ R : ℕ, BallBound intCellGeom R ((2*R+1)^3)) ∧
    ∀ K : ℕ, 3 ≤ K → GeomLaws (torusCellGeom K) ∧
      ∀ R : ℕ, BallBound (torusCellGeom K) R ((2*R+1)^3)

variable {I J Cell Grp P Skel : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp] [MeasurableSpace P]

/-- Definition 7.5 (`def:surgery-move`): realization of the explicit action as finite and completed kernels. -/
def KernelRealizationStatement (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (RM : RouteMap G Skel) (p : ComparisonData) : Prop :=
  GoodFiber G D F RM p → ∀ (a : Grp) (Γ : Skel),
    ∃ q Q : ProbabilityTheory.Kernel (State I J P) (State I J P),
      (∀ x, q x Set.univ ≤ 1) ∧ ProbabilityTheory.IsMarkovKernel Q ∧
      Q = q + ProbabilityTheory.Kernel.withDensity ProbabilityTheory.Kernel.id (fun x _ => 1-q x Set.univ) ∧
      ∀ f : State I J P → ℝ≥0∞, Measurable f → ∀ x,
        (∫⁻ y, f y ∂q x) = ∑ u : LabeledRoute G D a,
          F.qAct u.selected u.perm (fun τ => u.R RM τ Γ)
            (fun τ ω => f ⟨τ,ω⟩) x.matching x.paths
/-- Lemma 7.13 (`lem:surgery-cross`): four-term conversion to the actual signed Bochner product. -/
def SignedBochnerStatement (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (RM : RouteMap G Skel) (p : ComparisonData) : Prop :=
  GoodFiber G D F RM p → ComparisonParameters p → BallBound G p.Rint p.Cint →
  ∀ (a b : Grp) (u : LabeledRoute G D a) (v : LabeledRoute G D b) (Γ Γ' : Skel),
    PairFinite D F RM u v Γ Γ' ∧
    let f := fun x : State I J P =>
      ((incoming D F RM u Γ x.matching x.paths).toReal - (u.R RM x.matching Γ).toReal) *
      ((incoming D F RM v Γ' x.matching x.paths).toReal - (v.R RM x.matching Γ').toReal)
    Integrable f F.μE ∧ (∫ x, f x ∂F.μE) = signedPair D F RM u v Γ Γ'

end SFLean.Surgery
