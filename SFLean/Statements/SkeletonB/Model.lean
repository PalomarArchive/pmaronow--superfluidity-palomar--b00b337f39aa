module

public import SFLean.Statements.Surgery.Bridges
public import SFLean.Statements.Variance.Mixture
public import SFLean.Statements.Variance.Fibers
public import SFLean.Statements.Variance.Completion

@[expose] public section

/-!
# Definitions 7.1, 7.2 and 7.5: exposed families for Theorem 7.14
Source: `06-surgery.tex` (`def:surgery-system`, `def:surgery-hypotheses`,
`def:surgery-move`). Data carry no laws; all properties are separate predicates.
Rows and slots may vary with E. Global states have an explicit measurable encoding.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal Classical
namespace SFLean.SkeletonB

/-- Definition 7.1 (`def:surgery-system`): data for all exposed fibers. -/
structure SurgeryModel where
  /-- Definition 7.1 (`def:surgery-system`): exposed data space. -/
  Exp : Type
  /-- Definition 7.1 (`def:surgery-system`): measurable exposed data. -/
  [expMeas : MeasurableSpace Exp]
  /-- Definition 7.1 (`def:surgery-system`): common global state space. -/
  X : Type
  /-- Definition 7.1 (`def:surgery-system`): measurable global states. -/
  [stateMeas : MeasurableSpace X]
  /-- Definition 7.1 (`def:surgery-system`): cells of the fixed lattice. -/
  Cell : Type
  /-- Definition 7.1 (`def:surgery-system`): decidable finite cell tests. -/
  [cellEq : DecidableEq Cell]
  /-- Definition 7.2 (`def:surgery-hypotheses`): finite-environment measurable structure. -/
  [envMeas : MeasurableSpace (Finset Cell)]
  /-- Definition 7.1 (`def:surgery-system`): common path space. -/
  Path : Type
  /-- Definition 7.1 (`def:surgery-system`): measurable paths. -/
  [pathMeas : MeasurableSpace Path]
  /-- Definition 7.2 (`def:surgery-hypotheses`): skeleton space. -/
  Skel : Type
  /-- Definition 7.2 (`def:surgery-hypotheses`): measurable skeletons. -/
  [skelMeas : MeasurableSpace Skel]
  /-- Definition 7.1 (`def:surgery-system`): retained row types at E. -/
  I : Exp → Type
  /-- Definition 7.1 (`def:surgery-system`): finite rows. -/
  [rowFinite : ∀ E, Fintype (I E)]
  /-- Definition 7.1 (`def:surgery-system`): decidable rows. -/
  [rowEq : ∀ E, DecidableEq (I E)]
  /-- Definition 7.1 (`def:surgery-system`): retained slot types at E. -/
  J : Exp → Type
  /-- Definition 7.1 (`def:surgery-system`): finite slots. -/
  [slotFinite : ∀ E, Fintype (J E)]
  /-- Definition 7.1 (`def:surgery-system`): decidable slots. -/
  [slotEq : ∀ E, DecidableEq (J E)]
  /-- Definition 7.1 (`def:surgery-system`): cell geometry. -/
  geom : Surgery.CellGeom Cell
  /-- Definition 7.1 (`def:surgery-system`): active region, independent of E. -/
  active : Finset Cell
  /-- Definition 7.1 (`def:surgery-system`): number of one-based groups. -/
  m : ℕ
  /-- Definition 7.1 (`def:surgery-system`): common per-cell group budget. -/
  M : ℕ
  /-- Definition 7.1 (`def:surgery-system`): common bad-cell threshold. -/
  mst : ℕ
  /-- Definition 7.1 (`def:surgery-system`): row accessibility and anchors. -/
  rows : ∀ E, Surgery.RowData (I E) (J E) Cell ℕ
  /-- Definition 7.1 (`def:surgery-system`): unnormalized fiber measures and checks. -/
  fiber : ∀ E, Surgery.Fiber (I E) (J E) Path
  /-- Definition 7.2 (`def:surgery-hypotheses`): common routing map. -/
  router : Surgery.RouteMap geom Skel
  /-- Definition 7.2 (`def:surgery-hypotheses`): mass and comparison parameters. -/
  cmp : Surgery.ComparisonData
  /-- Definition 7.1 (`def:surgery-system`): exposed-data law ν. -/
  ν : Measure Exp
  /-- Definition 7.1 (`def:surgery-system`): matching law μ. -/
  μ : Measure X
  /-- Definition 7.2 (`def:surgery-hypotheses`): skeleton law. -/
  skelLaw : Measure Skel
  /-- Definition 7.1 (`def:surgery-system`): global exposed coordinate. -/
  exposed : X → Exp
  /-- Definition 7.1 (`def:surgery-system`): put a fixed-fiber state into X. -/
  embed : ∀ E, Surgery.State (I E) (J E) Path → X
  /-- Definition 7.1 (`def:surgery-system`): read the matching and paths of a state. -/
  decode : (x : X) → Surgery.State (I (exposed x)) (J (exposed x)) Path
  /-- Definition 7.1 (`def:surgery-system`): disintegration on the common space X. -/
  cond : ProbabilityTheory.Kernel Exp X
  /-- Definition 7.1 (`def:surgery-system`): original natural labels of finite rows. -/
  rowCode : ∀ E, I E → ℕ
  /-- Definition 7.1 (`def:surgery-system`): original natural labels of finite slots. -/
  slotCode : ∀ E, J E → ℕ
  /-- Definition 7.1 (`def:surgery-system`): row-slot path measures in common coordinates. -/
  codedKernel : ProbabilityTheory.Kernel ((Exp × ℕ) × ℕ) Path
  /-- Definition 7.1 (`def:surgery-system`): finite retained row labels. -/
  rowLabels : Exp → Finset ℕ
  /-- Definition 7.1 (`def:surgery-system`): finite retained slot labels. -/
  slotLabels : Exp → Finset ℕ
  /-- Definition 7.1 (`def:surgery-system`): anchors in original labels. -/
  codedAnchor : Exp → ℕ → Cell
  /-- Definition 7.1 (`def:surgery-system`): groups in original labels. -/
  codedGroup : Exp → ℕ → ℕ
  /-- Definition 7.1 (`def:surgery-system`): accessibility in original labels. -/
  codedAccess : Exp → ℕ → ℕ → Bool
  /-- Definition 7.1 (`def:surgery-system`): permitted sets in original labels. -/
  codedPermitted : Exp → ℕ → ℕ → Set Path
  /-- Definition 7.1 (`def:surgery-system`): check sets in original labels. -/
  codedCheck : Exp → ℕ → ℕ → Set (Path × Path)
  /-- Definition 7.1 (`def:surgery-system`): readable matching coordinates on X. -/
  matchingCode : X → ℕ → ℕ
  /-- Definition 7.1 (`def:surgery-system`): readable path coordinates on X. -/
  pathsCode : X → ℕ → Path
  /-- Definition 7.5 (`def:surgery-move`): selected Borel good-fiber set. -/
  good : Set Exp
  /-- Definition 7.5 (`def:surgery-move`): skeleton-indexed accepted group kernels. -/
  accepted : ℕ → ProbabilityTheory.Kernel (Skel × X) X
  /-- Definition 7.5 (`def:surgery-move`): average accepted kernel, identified separately. -/
  averageAccepted : ProbabilityTheory.Kernel X X

attribute [instance] SurgeryModel.expMeas SurgeryModel.stateMeas SurgeryModel.cellEq
  SurgeryModel.pathMeas SurgeryModel.skelMeas SurgeryModel.rowFinite SurgeryModel.rowEq
  SurgeryModel.slotFinite SurgeryModel.slotEq SurgeryModel.envMeas

namespace SurgeryModel
variable (S : SurgeryModel)
/-- Definition 7.5 (`def:surgery-move`): average accepted group kernel over skeletons. -/
def qGroup (a : ℕ) := Variance.mixture S.skelLaw (S.accepted a)
/-- Definition 7.5 (`def:surgery-move`): completed group kernel, using L2 completion. -/
def QGroup (a : ℕ) := Variance.completion (S.qGroup a)
/-- Definition 7.5 (`def:surgery-move`): completed global kernel, using L2 completion. -/
def Q := Variance.completion S.averageAccepted
/-- Definition 7.5 (`def:surgery-move`): completed family on skeleton times global state. -/
def QFamily (a : ℕ) : ProbabilityTheory.Kernel (S.Skel × S.X) S.X :=
  S.accepted a + ProbabilityTheory.Kernel.withDensity
    (ProbabilityTheory.Kernel.deterministic Prod.snd measurable_snd)
    (fun z _ => 1 - S.accepted a z Set.univ)
/-- Definition 7.1 (`def:surgery-system`): bad cells at a global state. -/
def bad (a : ℕ) (x : S.X) : Finset S.Cell :=
  Surgery.bad (S.rows (S.exposed x)) a (S.decode x).matching
/-- Definition 7.1 (`def:surgery-system`): vulnerable cells at a global state. -/
def vulnerable (a : ℕ) (x : S.X) : Finset S.Cell :=
  Surgery.vuln (S.rows (S.exposed x)) a (S.decode x).matching
/-- Equation (7.7) (`eq:surgery-likelihood`): global likelihood, extended by one off E₀. -/
def likelihood (a : ℕ) (Γ : S.Skel) (x : S.X) : ℝ≥0∞ :=
  if S.exposed x ∈ S.good then
    Surgery.likelihoodENN S.geom (S.rows (S.exposed x)) (S.fiber (S.exposed x))
      S.router a Γ (S.decode x).matching (S.decode x).paths else 1
/-- Theorem 7.14 (`thm:surgery`), Step 7: skeleton-averaged group density. -/
def groupDensity (a : ℕ) (x : S.X) : ℝ≥0∞ := ∫⁻ Γ, S.likelihood a Γ x ∂S.skelLaw
/-- Theorem 7.14 (`thm:surgery`), Step 8: uniform group average; used with m ≥ 1. -/
def density (x : S.X) : ℝ≥0∞ :=
  (S.m : ℝ≥0∞)⁻¹ * ∑ a ∈ Finset.Icc 1 S.m, S.groupDensity a x
/-- Definition 7.1 (`def:surgery-system`): measurable original-label realization.
These are standing Borel data requirements, separate from the density to be proved. -/
def MeasurableFamilyLaws : Prop :=
  Measurable S.rowLabels ∧ Measurable S.slotLabels ∧
  (∀ i, Measurable (fun E => S.codedGroup E i)) ∧
  (∀ i v, MeasurableSet {E | S.codedAnchor E i = v}) ∧
  (∀ i j, Measurable (fun E => S.codedAccess E i j)) ∧
  (∀ i j, MeasurableSet {z : S.Exp × S.Path | z.2 ∈ S.codedPermitted z.1 i j}) ∧
  (∀ i k, MeasurableSet {z : S.Exp × (S.Path × S.Path) |
    z.2 ∈ S.codedCheck z.1 i k}) ∧
  (∀ i, Measurable (fun x => S.matchingCode x i)) ∧
  (∀ i, Measurable (fun x => S.pathsCode x i)) ∧
  ∀ E, Function.Injective (S.rowCode E) ∧ Function.Injective (S.slotCode E) ∧
    Finset.univ.image (S.rowCode E) = S.rowLabels E ∧
    Finset.univ.image (S.slotCode E) = S.slotLabels E ∧
    (∀ i, (S.rows E).anch i = S.codedAnchor E (S.rowCode E i) ∧
      (S.rows E).grp i = S.codedGroup E (S.rowCode E i)) ∧
    (∀ i j, (S.rows E).A i j = S.codedAccess E (S.rowCode E i) (S.slotCode E j) ∧
      (S.fiber E).K i j = S.codedKernel ((E,S.rowCode E i),S.slotCode E j) ∧
      (S.fiber E).permitted i j = S.codedPermitted E (S.rowCode E i) (S.slotCode E j)) ∧
    (∀ i k, (S.fiber E).ok i k = S.codedCheck E (S.rowCode E i) (S.rowCode E k)) ∧
    (∀ y i, S.matchingCode (S.embed E y) (S.rowCode E i) = S.slotCode E (y.matching i) ∧
      S.pathsCode (S.embed E y) (S.rowCode E i) = y.paths i)
/-- Definition 7.1 (`def:surgery-system`): concrete family and disintegration laws.
Equal row/slot cardinality and path-measure laws hold at every E, including null fibers.
Only positive finite normalization and the conditional-law identification are ν-a.e. -/
def MatchingLaws : Prop :=
  S.MeasurableFamilyLaws ∧ Countable S.Cell ∧
  StandardBorelSpace S.Exp ∧ StandardBorelSpace S.X ∧ StandardBorelSpace S.Path ∧
  IsProbabilityMeasure S.ν ∧ IsProbabilityMeasure S.μ ∧
  Measurable S.exposed ∧ S.μ.map S.exposed = S.ν ∧
  ProbabilityTheory.IsMarkovKernel S.cond ∧
  Variance.DisintegrationHolds S.μ S.exposed S.cond ∧
  1 ≤ S.m ∧ 1 ≤ S.M ∧ 4 ≤ S.mst ∧ Surgery.GeomLaws S.geom ∧
  (∀ E, Nonempty (S.I E ≃ S.J E) ∧
    (∀ i j, IsFiniteMeasure ((S.fiber E).K i j)) ∧
    (∀ i j, MeasurableSet ((S.fiber E).permitted i j)) ∧
    (∀ i j, (S.fiber E).K i j ((S.fiber E).permitted i j)ᶜ = 0) ∧
    (∀ i k, i ≠ k → MeasurableSet ((S.fiber E).ok i k)) ∧
    (∀ i k, i ≠ k → ∀ ω ω',
      (ω,ω') ∈ (S.fiber E).ok i k ↔ (ω',ω) ∈ (S.fiber E).ok k i)) ∧
  (∀ E, (S.rows E).Λact = S.active ∧ (S.rows E).M = S.M ∧
    (S.rows E).mstar = S.mst ∧ Surgery.RowLaws (S.rows E) ∧
    (∀ i, (S.rows E).grp i ∈ Finset.Icc 1 S.m) ∧
    Measurable (S.embed E) ∧
    (∀ y, S.exposed (S.embed E y) = E) ∧
    (∀ x, S.exposed x = E → ∃ y, S.embed E y = x) ∧
    Function.Injective (S.embed E)) ∧
  (∀ᵐ E ∂S.ν, Surgery.FiberBase (S.fiber E) ∧
    S.cond E = ((S.fiber E).μE).map (S.embed E))
/-- Definition 7.2 (H4) (`def:surgery-hypotheses`): unconditional prescribed-set bound. -/
def H4 (p : ℝ) : Prop :=
  ∀ a ∈ Finset.Icc 1 S.m, ∀ F : Finset S.Cell,
    S.μ {x | F ⊆ S.vulnerable a x} ≤ ENNReal.ofReal (p ^ F.card)
/-- Definition 7.2 (H4+) (`def:surgery-hypotheses`): union of two groups under μ. -/
def H4plus (px : ℝ) : Prop :=
  ∀ a ∈ Finset.Icc 1 S.m, ∀ b ∈ Finset.Icc 1 S.m, a ≠ b → ∀ F : Finset S.Cell,
    S.μ {x | F ⊆ S.vulnerable a x ∪ S.vulnerable b x} ≤ ENNReal.ofReal (px ^ F.card)
/-- Definition 7.2 (`def:surgery-hypotheses`): fixed-fiber analytic hypotheses, ν-a.e. -/
def AnalyticLaws : Prop :=
  Surgery.MassParameters S.cmp ∧ S.cmp.Cint = (2*S.cmp.Rint+1)^3 ∧
  Surgery.BallBound S.geom S.cmp.Rint S.cmp.Cint ∧
  ∀ᵐ E ∂S.ν, Surgery.FiberHypotheses S.geom (S.rows E) (S.fiber E) S.cmp
/-- Definition 7.5 (`def:surgery-move`): kernel action and exceptional-fiber convention.
New obligation: fixed-fiber existence alone does not give a jointly measurable family. -/
def ConstructionLaws : Prop :=
  (∀ a ∈ Finset.Icc 1 S.m, (∀ z, S.accepted a z Set.univ ≤ 1) ∧
    (∀ x, S.exposed x ∉ S.good → ∀ Γ, S.accepted a (Γ,x) = 0) ∧
    (∀ E ∈ S.good, ∀ Γ, ∀ f : S.X → ℝ≥0∞, Measurable f →
      ∀ y : Surgery.State (S.I E) (S.J E) S.Path,
      (∫⁻ z, f z ∂S.accepted a (Γ,S.embed E y)) =
        ∑ u : Surgery.LabeledRoute S.geom (S.rows E) a,
          (S.fiber E).qAct u.selected u.perm (fun τ => u.R S.router τ Γ)
            (fun τ ω => f (S.embed E ⟨τ,ω⟩)) y.matching y.paths)) ∧
  (∀ x A, S.averageAccepted x A =
    (S.m : ℝ≥0∞)⁻¹ * ∑ a ∈ Finset.Icc 1 S.m, S.qGroup a x A) ∧
  (∀ x, S.embed (S.exposed x) (S.decode x) = x)
end SurgeryModel

/-- Definition 7.2 (`def:surgery-hypotheses`): route constants independent of group data. -/
structure RouteConstants where
  /-- Definition 7.2 (`def:surgery-hypotheses`): scale threshold. -/
  K0 : ℕ
  /-- Definition 7.2 (`def:surgery-hypotheses`): encounter exponent. -/
  κ : ℝ
  /-- Definition 7.2 (`def:surgery-hypotheses`): rejection base threshold. -/
  p0 : ℝ
  /-- Definition 7.2 (`def:surgery-hypotheses`): acceptance constant. -/
  Cacc : ℝ
  /-- Definition 7.2 (`def:surgery-hypotheses`): stability coefficient, sign unchanged here. -/
  Cch : ℝ
  /-- Definition 7.2 (`def:surgery-hypotheses`): environmental base at exponent c. -/
  penv : ℝ → ℝ
  /-- Definition 7.2 (`def:surgery-hypotheses`): finite moment coefficient at exponent c. -/
  Cfin : ℝ → ℝ

/-- Definition 7.2 (`def:surgery-hypotheses`): prescribed-set property for an environment law. -/
def Prescribed (S : SurgeryModel) (β : Measure (Finset S.Cell)) (p : ℝ) : Prop :=
  (∀ᵐ V ∂β, V ⊆ S.active) ∧
  ∀ F : Finset S.Cell, β {V | F ⊆ V} ≤ ENNReal.ofReal (p ^ F.card)
/-- Definition 7.2 (H5)(b) (`def:surgery-hypotheses`): independent environment and skeleton.
The measurable structure on finite environments is discrete, as for a countable lattice. -/
def H5b (S : SurgeryModel) (r : RouteConstants) : Prop :=
  ∀ (β : Measure (Finset S.Cell)), IsProbabilityMeasure β →
    ∀ p ∈ Set.Icc (0 : ℝ) 1, p ≤ r.p0 → Prescribed S β p →
      (β.prod S.skelLaw) {z | S.router.route z.1 z.2 = none} ≤ ENNReal.ofReal (r.Cacc*p)
/-- Definition 7.2 (H5)(d) (`def:surgery-hypotheses`): unconditional product-law moment. -/
def H5d (S : SurgeryModel) (r : RouteConstants) (K : ℕ) : Prop :=
  ∀ c : ℝ, 0 ≤ c → ∀ p ∈ Set.Icc (0 : ℝ) 1, p ≤ r.penv c →
  ∀ ε' ∈ Set.Icc (0 : ℝ) (r.κ/2), ∀ β : Measure (Finset S.Cell),
    IsProbabilityMeasure β → Prescribed S β p →
      (∫⁻ z, ENNReal.ofReal (Real.exp (ε' * Surgery.encounter S.geom S.cmp.R
        (S.router.skelCells z.2.1) (S.router.skelCells z.2.2) +
        c * Surgery.Astar S.router S.cmp.Rc z.1 z.2.1 z.2.2))
        ∂(β.prod (S.skelLaw.prod S.skelLaw))) ≤ ENNReal.ofReal (1+r.Cfin c/K)
/-- Definition 7.2 (H5) (`def:surgery-hypotheses`): route laws at one generic scale K. -/
def H5 (S : SurgeryModel) (r : RouteConstants) (K : ℕ) : Prop :=
  StandardBorelSpace S.Skel ∧ Countable S.Cell ∧ S.envMeas = ⊤ ∧
  IsProbabilityMeasure S.skelLaw ∧
  0 < r.κ ∧ 0 < r.p0 ∧ (∀ c ≥ 0, 0 < r.penv c) ∧
  max S.cmp.Rint 1 ≤ S.cmp.R ∧ S.cmp.R+2 ≤ S.cmp.Rc ∧
  (∀ (B : Finset S.Cell) (γ : Option (Surgery.Route S.geom)),
    MeasurableSet {Γ | S.router.route B Γ = γ}) ∧
  (∀ l : List S.Cell, MeasurableSet {Γ | S.router.skelCells Γ = l}) ∧
  (∀ a, Measurable (S.bad a)) ∧ (∀ a, Measurable (S.vulnerable a)) ∧
  (∀ E, Surgery.H5a (S.rows E) S.router) ∧
  (∀ Γ Γ' V B, V ⊆ S.active → B ⊆ V →
    Surgery.H5c S.router S.cmp.R S.cmp.Rc r.Cch Γ Γ' V B) ∧
  (r.K0 ≤ K → 0 < K → H5b S r ∧ H5d S r K)
end SFLean.SkeletonB
