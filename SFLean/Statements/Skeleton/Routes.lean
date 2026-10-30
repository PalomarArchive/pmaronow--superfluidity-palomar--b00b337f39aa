module

public import Mathlib.Probability.Kernel.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import SFLean.Statements.Skeleton.Geometry

@[expose] public section

noncomputable section
open MeasureTheory Real
open scoped ENNReal
namespace SFLean.Skeleton

/-- Definition 7.2 (`def:surgery-hypotheses`): route comparison constants in (H5). -/
structure RouteCoefficients where
  /-- The lattice threshold, independent of the group count. -/
  K0 : ℕ
  /-- The encounter radius. -/
  R : ℕ
  /-- The component range. -/
  Rc : ℕ
  /-- The encounter exponential coefficient. -/
  κ : ℝ
  /-- The shared component exponential coefficient of Section 10.3 Step 3. -/
  ξ : ℝ
  /-- The router's numerical base. -/
  p0 : ℝ
  /-- The router's acceptance coefficient. -/
  Cacc : ℝ
  /-- The stability coefficient. -/
  Cch : ℝ
  /-- The two nominal excess coefficients, shared by both families. -/
  Ch : ℝ
  /-- Definition 7.2 (`def:surgery-hypotheses`): the recorded Cs datum or requirement, with its displayed dependencies. -/
  Cs : ℝ
  /-- The final excess coefficient, as a function of the exponent. -/
  Cfin : ℝ → ℝ

/-- Definition 7.2 (`def:surgery-hypotheses`): route coefficients with a chosen environment window. -/
structure RouteConstants extends RouteCoefficients where
  /-- Environment base, chosen after the exponential coefficients. -/
  penv : ℝ → ℝ

/-- Lemma 7.13 (`lem:surgery-cross`): the cross group exponent before the environment choice. -/
def RouteCoefficients.theta (rc : RouteCoefficients) : ℝ := min (rc.κ / 2) (1 / max 1 rc.Cch)
/-- Lemma 7.13 (`lem:surgery-cross`): reconstruction exponent before the base choice. -/
def RouteCoefficients.crossExponent (rc : RouteCoefficients) : ℝ := rc.theta * rc.Cch
/-- Theorem 7.14 (`thm:surgery`): cross coefficient before the base choice. -/
def RouteCoefficients.Ccross (rc : RouteCoefficients) : ℝ := 8 * rc.Cfin rc.crossExponent / rc.theta
/-- Lemma 7.13 (`lem:surgery-cross`): the cross group exponent. -/
def RouteConstants.theta (rc : RouteConstants) : ℝ := min (rc.κ / 2) (1 / max 1 rc.Cch)
/-- Lemma 7.13 (`lem:surgery-cross`): the cross group reconstruction coefficient. -/
def RouteConstants.crossExponent (rc : RouteConstants) : ℝ := rc.theta * rc.Cch
/-- Theorem 7.14 (`thm:surgery`): the cross group comparison coefficient. -/
def RouteConstants.Ccross (rc : RouteConstants) : ℝ :=
  8 * rc.Cfin rc.crossExponent / rc.theta
/-- Theorem 7.14 (`thm:surgery`): the same group comparison coefficient. -/
def RouteConstants.Cstar (rc : RouteConstants) (εmax crec : ℝ) : ℝ :=
  2 * rc.Cfin (2 * crec) / (1 - exp (-2 * min εmax crec))

/-- Definition 7.2 (`def:surgery-hypotheses`): the route data used by L1.
Reading: pair stability remains a named geometric predicate, to be realized by L5b.
-/
structure RouteModel (Cell : Type) where
  /-- Definition 7.2 (`def:surgery-hypotheses`): skeleton type; its standard Borel
  property is an explicit requirement of SkeletonMeasurable, not a proof field. -/
  Skeleton : Type
  /-- Definition 7.2 (`def:surgery-hypotheses`): the measurable structure supplied with the model type. -/
  [instSkeleton : MeasurableSpace Skeleton]
  /-- The measurable route space. -/
  Route : Type
  /-- Definition 7.2 (`def:surgery-hypotheses`): the measurable structure supplied with the model type. -/
  [instRoute : MeasurableSpace Route]
  /-- The measurable structure on routes with a rejection value. -/
  [instOutput : MeasurableSpace (Option Route)]
  /-- The measurable structure on finite environments. -/
  [instEnvironment : MeasurableSpace (Finset Cell)]
  /-- The measurable structure for the skeleton's finite cell sequence. -/
  [instWalk : MeasurableSpace (List Cell)]
  /-- Definition 7.2 (`def:surgery-hypotheses`): finite cell sequence of a skeleton. -/
  walk : Skeleton → List Cell
  /-- The skeleton law, named p in Definition 7.2. -/
  law : Measure Skeleton
  /-- The routing map, with none denoting rejection. -/
  router : Set Cell → Skeleton → Option Route
  /-- The cells visited by a route. -/
  cells : Route → Finset Cell
  /-- The length of a route. -/
  length : Route → ℕ
  /-- The first homology coordinate. -/
  hom1 : Route → ℝ
  /-- The full homology vector used by Lemma 10.2. -/
  homology : Route → R3
  /-- The projected area of a route. -/
  area : Route → ℝ
  /-- The encounter count of two skeletons. -/
  encounter : ℕ → Skeleton → Skeleton → ℝ
  /-- The component contact count S_Rc. -/
  componentEncounter : ℕ → Skeleton → Skeleton → ℝ
  /-- The component overlap count A_star. -/
  overlap : ℕ → Finset Cell → Skeleton → Skeleton → ℝ
  /-- Definition 7.2(H5)(c) (`def:surgery-hypotheses`): abstract geometric contract
  for at most four to the overlap power compatible output pairs, the zero-overlap
  product identity, and the encounter charge for all pairs of environments (iii+).
  A realization must prove every displayed quantifier, not only consistent pairs. -/
  pairStability : ℕ → ℕ → ℝ → Prop
  /-- Proposition 6.6 (`prop:routes-nominal`): selected abstract geometric contract
  for closed positive-length skeleton walks and simple oriented accepted cycles.
  It does not stand for all length, anchor, occurrence or area clauses of parts (a),(b). -/
  geometric : ℕ → Prop
  /-- Component locality of the routing map. -/
  componentLocal : Prop

attribute [instance] RouteModel.instSkeleton RouteModel.instRoute

/-- Definition 7.2(H5) and the finite-walk construction of Section 6
(`def:surgery-hypotheses`, `prop:routes-nominal`): standard Borel skeletons,
measurable finite cell sequences, and measurable encounter and component counts. -/
def SkeletonMeasurable {Cell : Type} (r : RouteModel Cell) (R Rc : ℕ) : Prop :=
  letI : MeasurableSpace (List Cell) := r.instWalk
  letI : MeasurableSpace (Finset Cell) := r.instEnvironment
  StandardBorelSpace r.Skeleton ∧ Measurable r.walk ∧
  Measurable (fun z : r.Skeleton × r.Skeleton => r.encounter R z.1 z.2) ∧
  Measurable (fun z : r.Skeleton × r.Skeleton => r.componentEncounter Rc z.1 z.2) ∧
  Measurable (fun z : Finset Cell × (r.Skeleton × r.Skeleton) =>
    r.overlap Rc z.1 z.2.1 z.2.2)

/-- Proposition 6.15 and Definition 7.2(H5) (`prop:routes-router`, `def:surgery-hypotheses`):
measurable routing in each seed and jointly with a finite environment; accepted
cell sets are measurable data. Lattice environments are discrete in the realization. -/
def RouterMeasurable {Cell : Type} (r : RouteModel Cell) : Prop :=
  letI : MeasurableSpace (Option r.Route) := r.instOutput
  letI : MeasurableSpace (Finset Cell) := r.instEnvironment
  (∀ B : Set Cell, Measurable (r.router B)) ∧ Measurable r.cells ∧
  Measurable (fun z : Finset Cell × r.Skeleton => r.router (z.1 : Set Cell) z.2)

/-- Definition 7.2 (H4) (`def:surgery-hypotheses`): a finite random environment is rare. -/
def RareEnvironment {Cell : Type} [MeasurableSpace (Finset Cell)]
    (b : Measure (Finset Cell)) (p : ℝ) : Prop :=
  ∀ F : Finset Cell, b {B | F ⊆ B} ≤ ENNReal.ofReal (p ^ F.card)

/-- Definition 7.2 (H5) (`def:surgery-hypotheses`), in law form at a generic scale.
Reading: (c) is the named geometric predicate of RouteModel; (b) and (d) use all laws of
finite subsets, with the law of skeletons independent through iterated integration.
-/
def H5 {Cell : Type} (r : RouteModel Cell) (active : Finset Cell)
    (scale : ℕ) (rc : RouteConstants) : Prop :=
  letI : MeasurableSpace (Option r.Route) := r.instOutput
  letI : MeasurableSpace (Finset Cell) := r.instEnvironment
  SkeletonMeasurable r rc.R rc.Rc ∧ RouterMeasurable r ∧
  IsProbabilityMeasure r.law ∧ 123 ≤ rc.R ∧ rc.R + 2 ≤ rc.Rc ∧
  0 < rc.κ ∧ 0 < rc.p0 ∧ 0 ≤ rc.Cacc ∧ 0 ≤ rc.Cch ∧
  (∀ c ≥ 0, 0 < rc.penv c ∧ 0 ≤ rc.Cfin c) ∧
  (∀ B : Set Cell, B ⊆ (active : Set Cell) →
    Measurable (r.router B) ∧ ∀ Γ γ, r.router B Γ = some γ →
      (r.cells γ : Set Cell) ⊆ (active : Set Cell) \ B) ∧
  (∀ (b : Measure (Finset Cell)) (p : ℝ), IsProbabilityMeasure b → 0 ≤ p → p ≤ rc.p0 →
    (∀ᵐ B ∂b, B ⊆ active) → RareEnvironment b p →
    (∫⁻ B, r.law {Γ | r.router (B : Set Cell) Γ = none} ∂b) ≤ ENNReal.ofReal (rc.Cacc * p)) ∧
  r.pairStability rc.R rc.Rc rc.Cch ∧
  (∀ (c p ε : ℝ) (b : Measure (Finset Cell)), 0 ≤ c → 0 ≤ p → p ≤ rc.penv c →
    0 ≤ ε → ε ≤ rc.κ / 2 → IsProbabilityMeasure b →
    (∀ᵐ B ∂b, B ⊆ active) → RareEnvironment b p →
    (∫⁻ B, ∫⁻ Γ, ∫⁻ Γ', ENNReal.ofReal (exp (ε * r.encounter rc.R Γ Γ' +
      c * r.overlap rc.Rc B Γ Γ')) ∂r.law ∂r.law ∂b) ≤ ENNReal.ofReal (1 + rc.Cfin c / scale))

end SFLean.Skeleton
