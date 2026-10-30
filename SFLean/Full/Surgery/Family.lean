module

public import SFLean.Statements.SkeletonB.GlobalNodes
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

/-! Original-label data for the measurable Chapter 7 construction. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace SFLean.Full.Surgery

variable {E C P G : Type} [MeasurableSpace E] [MeasurableSpace P]
  [MeasurableSpace G] [DecidableEq C] [MeasurableSpace (Finset C)]

/-- A countable union of finite matching/path strata. The left summand is a padding value. -/
abbrev Code (P : Type) :=
  Σ ij : Finset ℕ × Finset ℕ, SFLean.Surgery.State ij.1 ij.2 ((Unit ⊕ P))

/-- Only data: the physical exposure package must supply these tables and laws. -/
structure Family (E C P G : Type) [MeasurableSpace E] [MeasurableSpace P]
    [MeasurableSpace G] [DecidableEq C] where
  rowLabels : E → Finset ℕ
  slotLabels : E → Finset ℕ
  anchor : E → ℕ → C
  group : E → ℕ → ℕ
  access : E → ℕ → ℕ → Bool
  pathKernel : Kernel ((E × ℕ) × ℕ) ((Unit ⊕ P))
  permitted : E → ℕ → ℕ → Set ((Unit ⊕ P))
  check : E → ℕ → ℕ → Set ((Unit ⊕ P) × (Unit ⊕ P))
  geom : SFLean.Surgery.CellGeom C
  router : SFLean.Surgery.RouteMap geom G
  cmp : SFLean.Surgery.ComparisonData
  active : Finset C
  m : ℕ
  M : ℕ
  mst : ℕ
  ν : Measure E
  skeletonLaw : Measure G

namespace Family
variable (D : Family E C P G)

abbrev Rows (e : E) := ↥(D.rowLabels e)
abbrev Slots (e : E) := ↥(D.slotLabels e)
abbrev FiberState (e : E) := SFLean.Surgery.State (D.Rows e) (D.Slots e) ((Unit ⊕ P))

/-- The exposed coordinate and the finite original-label stratum agree. -/
abbrev State := {z : E × Code P // z.2.1 = (D.rowLabels z.1, D.slotLabels z.1)}

def exposed (x : D.State) : E := x.1.1

def embed (e : E) (y : D.FiberState e) : D.State :=
  ⟨(e, ⟨(D.rowLabels e, D.slotLabels e), y⟩), rfl⟩

def decode (x : D.State) : D.FiberState (D.exposed x) :=
  Eq.mp (congrArg (fun ij : Finset ℕ × Finset ℕ =>
    SFLean.Surgery.State ij.1 ij.2 ((Unit ⊕ P))) x.2) x.1.2.2

def rows (e : E) : SFLean.Surgery.RowData (D.Rows e) (D.Slots e) C ℕ where
  anch i := D.anchor e i
  grp i := D.group e i
  A i j := D.access e i j
  Λact := D.active
  mstar := D.mst
  M := D.M

def fiber (e : E) : SFLean.Surgery.Fiber (D.Rows e) (D.Slots e) ((Unit ⊕ P)) where
  K i j := D.pathKernel ((e, i), j)
  permitted i j := D.permitted e i j
  ok i k := D.check e i k

/-- Off-index coordinates have a specified value even when P is empty. -/
def pathCode (x : D.State) (i : ℕ) : (Unit ⊕ P) :=
  if hi : i ∈ D.rowLabels (D.exposed x) then (D.decode x).paths ⟨i, hi⟩ else Sum.inl ()

def matchingCode (x : D.State) (i : ℕ) : ℕ :=
  if hi : i ∈ D.rowLabels (D.exposed x) then (D.decode x).matching ⟨i, hi⟩ else 0

theorem exposed_embed (e : E) (y : D.FiberState e) : D.exposed (D.embed e y) = e := rfl

theorem decode_embed (e : E) (y : D.FiberState e) : D.decode (D.embed e y) = y := rfl

theorem embed_decode (x : D.State) : D.embed (D.exposed x) (D.decode x) = x := by
  rcases x with ⟨⟨e, ⟨ij, y⟩⟩, h⟩
  dsimp at h
  cases h
  rfl

theorem embed_injective (e : E) : Function.Injective (D.embed e) := by
  intro x y h
  have hs := congrArg (fun x : D.State => x.1.2) h
  exact eq_of_heq (Sigma.mk.inj_iff.mp hs).2

/-- The raw measurable matching-system assumptions, with no constructed law. -/
def Input : Prop :=
  StandardBorelSpace E ∧ StandardBorelSpace P ∧ StandardBorelSpace G ∧
  Countable C ∧ (inferInstance : MeasurableSpace (Finset C)) = ⊤ ∧
  IsProbabilityMeasure D.ν ∧ IsProbabilityMeasure D.skeletonLaw ∧
  Measurable D.rowLabels ∧ Measurable D.slotLabels ∧
  (∀ i, Measurable (fun e => D.group e i)) ∧
  (∀ i v, MeasurableSet {e | D.anchor e i = v}) ∧
  (∀ i j, Measurable (fun e => D.access e i j)) ∧
  (∀ i j, MeasurableSet {z : E × (Unit ⊕ P) | z.2 ∈ D.permitted z.1 i j}) ∧
  (∀ i k, MeasurableSet {z : E × ((Unit ⊕ P) × (Unit ⊕ P)) |
    z.2 ∈ D.check z.1 i k}) ∧
  1 ≤ D.m ∧ 1 ≤ D.M ∧ 4 ≤ D.mst ∧ SFLean.Surgery.GeomLaws D.geom ∧
  (∀ e, Nonempty (D.Rows e ≃ D.Slots e) ∧ SFLean.Surgery.RowLaws (D.rows e) ∧
    (∀ i : D.Rows e, D.group e i ∈ Finset.Icc 1 D.m) ∧
    SFLean.Surgery.FiberLaws (D.fiber e) ∧
    (∀ i : D.Rows e, ∀ j : D.Slots e, Sum.inl () ∉ D.permitted e i j)) ∧
  ∀ᵐ e ∂D.ν, 0 < (D.fiber e).Ξ ∧ (D.fiber e).Ξ ≠ ⊤

end Family

/-- Constant scaling of a kernel does not require a uniform finite-mass bound. -/
def scaleKernel {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (c : ℝ≥0∞) (q : Kernel X Y) : Kernel X Y where
  toFun x := c • q x
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    exact measurable_const.mul (q.measurable_coe hs)

/-- A fixed uniform average over the one-based group labels. -/
def averageKernel {X : Type} [MeasurableSpace X] (m : ℕ) (p : Measure G)
    (q : ℕ → Kernel (G × X) X) : Kernel X X :=
  scaleKernel (m : ℝ≥0∞)⁻¹ (∑ a ∈ Finset.Icc 1 m, SFLean.Variance.mixture p (q a))

namespace Family
variable (D : Family E C P G)

/-- A transparent view into the frozen L3/L2 adapter vocabulary. -/
def view (κ : Kernel E D.State) (B : Set E) (q : ℕ → Kernel (G × D.State) D.State) :
    SFLean.SkeletonB.SurgeryModel where
  Exp := E
  X := D.State
  Cell := C
  Path := (Unit ⊕ P)
  Skel := G
  I := D.Rows
  J := D.Slots
  geom := D.geom
  active := D.active
  m := D.m
  M := D.M
  mst := D.mst
  rows := D.rows
  fiber := D.fiber
  router := D.router
  cmp := D.cmp
  ν := D.ν
  μ := κ ∘ₘ D.ν
  skelLaw := D.skeletonLaw
  exposed := D.exposed
  embed := D.embed
  decode := D.decode
  cond := κ
  rowCode _ i := i
  slotCode _ j := j
  codedKernel := D.pathKernel
  rowLabels := D.rowLabels
  slotLabels := D.slotLabels
  codedAnchor := D.anchor
  codedGroup := D.group
  codedAccess := D.access
  codedPermitted := D.permitted
  codedCheck := D.check
  matchingCode := D.matchingCode
  pathsCode := D.pathCode
  good := B
  accepted := q
  averageAccepted := averageKernel D.m D.skeletonLaw q

end Family
end SFLean.Full.Surgery
