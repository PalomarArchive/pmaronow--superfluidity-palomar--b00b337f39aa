module

public import SFLean.Statements.Surgery.Infrastructure
public import SFLean.Imports.Surgery.Ch07

@[expose] public section

/-!
# Chapter 7: fixed-fiber outputs and deterministic assembly estimates
Source: `06-surgery.tex`, Lemma 7.13 and Theorem 7.14, Steps 1–6.
The faithful same-group contract retains the printed sign gap; V2 adds C_ch ≥ 0.
The global theorem, exposed-data measurability, and Steps 7–8 are assigned to L1.
-/
noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery
variable {I J Cell Grp P Skel : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp] [MeasurableSpace P]

/-- Lemma 7.4 (`lem:surgery-sectors`): crossed-pairing statements and their (H2) mass consequence.
Formalized for labeled routes whose selected rows lie in one group (the only case used in Theorem 7.14); the paper states it for all π, π′ ∈ Π_E. -/
def LemSurgerySectorsStatement (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (p : ComparisonData) : Prop :=
  SectorsCombinatorialStatement G D ∧
    (H2at G D F p.zlo p.zhi → ∀ i l, crossed G D i l →
      (p.zlo : ℝ≥0∞) ≤ F.K i l Set.univ ∧ F.K i l Set.univ ≤ p.zhi)

/-- Lemma 7.12 (`lem:surgery-labels`): four elementary scalar inequalities used in the proof. -/
def ScalarEstimatesStatement : Prop :=
  (∀ (η : ℝ) (J : ℕ), 0 ≤ η → η ≤ 1/2 → encounterLoss η J ≤ Real.exp (8*η*J)) ∧
  (∀ (n n' mstar k : ℕ), 0 < n → 0 < mstar → mstar ≤ n' → n ≤ n'+k →
    (n : ℝ)/n' ≤ Real.exp ((k : ℝ)/mstar)) ∧
  (∀ (x : ℝ) (J : ℕ), 0 ≤ x → (1+x)^J ≤ Real.exp (x*J)) ∧
  (∀ ε₀ x : ℝ, 0 < ε₀ → ε₀ ≤ x →
    0 < 1-Real.exp (-2*ε₀) ∧ Real.exp x * (1-Real.exp (-2*ε₀)) ≤ Real.exp (2*x)-1)

/-- Theorem 7.14 (`thm:surgery`), Steps 3–6: pointwise signed sum with C_ch ≥ 0 explicit. -/
def PointwiseSameGroupStatement (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (RM : RouteMap G Skel) : Prop :=
  GeomLaws G → RowLaws D → H5a D RM →
  ∀ (R Rc : ℕ) (Gcost lam η εmax crec Cch : ℝ),
    1 ≤ R → R+2 ≤ Rc → 1 ≤ Gcost → 1 ≤ lam → (D.M : ℝ) ≤ lam*D.mstar →
    0 ≤ η → η ≤ 1/2 → 0 < εmax → 0 ≤ Cch →
    Real.log 4 + Cch*εmax ≤ crec → epsilon D.mstar Gcost lam η ≤ εmax →
    ∀ (a : Grp) (σ : I ≃ J) (Γ Γ' : Skel),
    H5c RM R Rc Cch Γ Γ' (vuln D a σ) (bad D a σ) →
    0 < epsilon0 εmax crec ∧
    (∑ γ : ActiveRoute G D, ∑ γ' : ActiveRoute G D,
      routeSigma D RM R Gcost η a γ.toRoute γ'.toRoute σ Γ Γ') ≤
      sameGroupFactor εmax crec *
        (Real.exp (2*εmax*encounter G R (RM.skelCells Γ) (RM.skelCells Γ') +
          2*crec*Astar RM Rc (vuln D a σ) Γ Γ')-1)

/-- Lemma 7.13 (`lem:surgery-cross`), part (3): deterministic weighted rate sum and envelope. -/
def PointwiseCrossGroupStatement (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (RM : RouteMap G Skel) : Prop :=
  RowLaws D → H5a D RM → ∀ (R Rc : ℕ) (η Cch : ℝ), 0 ≤ η → η ≤ 1/2 →
  ∀ (a b : Grp) (σ : I ≃ J) (Γ Γ' : Skel),
    H5c RM R Rc Cch Γ Γ' (bad D a σ ∪ bad D b σ) ∅ →
    (JR R (RM.route (bad D a σ) Γ) (RM.route (bad D b σ) Γ') : ℝ) ≤ Xab D RM R Rc Cch a b σ Γ Γ' ∧
    (∑ u : LabeledRoute G D a, ∑ v : LabeledRoute G D b,
      (encounterLoss η (JR R (some u.1.toRoute) (some v.1.toRoute))-1) *
        (u.R RM σ Γ).toReal * (v.R RM σ Γ').toReal) ≤
      encounterLoss η (JR R (RM.route (bad D a σ) Γ) (RM.route (bad D b σ) Γ'))-1 ∧
    encounterLoss η (JR R (RM.route (bad D a σ) Γ) (RM.route (bad D b σ) Γ'))-1 ≤
      Real.exp (8*η*Xab D RM R Rc Cch a b σ Γ Γ')-1

/-- Lemma 7.13 (`lem:surgery-cross`), part (4), generic endpoint interpolation form.
The sole environmental input is H5dInstanceStatement; its law and conditioning are explicit. -/
def ExponentialInterpolationStatement : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω), IsProbabilityMeasure μ →
  ∀ (X : Ω → ℝ) (θx b θ : ℝ), Measurable X → 0 < θx → 0 ≤ θ → θ ≤ θx →
    H5dInstanceStatement μ X θx b →
    (∫⁻ x, ENNReal.ofReal (Real.exp (θ*X x)) ∂μ) ≠ ⊤ ∧
    (∫⁻ x, ENNReal.ofReal (Real.exp (θ*X x)) ∂μ) ≤ ENNReal.ofReal (1+(θ/θx)*b)

/-- Lemma 7.13 (`lem:surgery-cross`), part (2), including all finiteness and the zero case. -/
def LemSurgeryCrossPart2Statement (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (RM : RouteMap G Skel) (p : ComparisonData) : Prop :=
  GoodFiber G D F RM p → ComparisonParameters p → BallBound G p.Rint p.Cint →
  ∀ (a b : Grp), a ≠ b → ∀ (u : LabeledRoute G D a) (v : LabeledRoute G D b) (Γ Γ' : Skel),
    PairFinite D F RM u v Γ Γ' ∧
    signedPair D F RM u v Γ Γ' ≤
      (encounterLoss p.ηloc (JR p.R (some u.1.toRoute) (some v.1.toRoute))-1) *
        F.matchingMean (fun σ => (u.R RM σ Γ).toReal * (v.R RM σ Γ').toReal) ∧
    (JR p.R (some u.1.toRoute) (some v.1.toRoute) = 0 → signedPair D F RM u v Γ Γ' = 0)

/-- Lemma 7.13 (`lem:surgery-cross`), part (3), both fiber inequalities with all finite terms. -/
def FiberCrossGroupStatement (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (RM : RouteMap G Skel) (p : ComparisonData) : Prop :=
  GoodFiber G D F RM p → ComparisonParameters p → BallBound G p.Rint p.Cint →
  ∀ (Cch : ℝ) (a b : Grp), a ≠ b → ∀ (Γ Γ' : Skel),
    (∀ σ : I ≃ J, H5c RM p.R p.Rc Cch Γ Γ' (bad D a σ ∪ bad D b σ) ∅) →
    (∀ (u : LabeledRoute G D a) (v : LabeledRoute G D b), PairFinite D F RM u v Γ Γ') ∧
    (∀ σ : I ≃ J,
      (JR p.R (RM.route (bad D a σ) Γ) (RM.route (bad D b σ) Γ') : ℝ) ≤
        Xab D RM p.R p.Rc Cch a b σ Γ Γ') ∧
    (∑ u : LabeledRoute G D a, ∑ v : LabeledRoute G D b, signedPair D F RM u v Γ Γ') ≤
      F.matchingMean (fun σ =>
        encounterLoss p.ηloc (JR p.R (RM.route (bad D a σ) Γ) (RM.route (bad D b σ) Γ'))-1) ∧
    F.matchingMean (fun σ =>
        encounterLoss p.ηloc (JR p.R (RM.route (bad D a σ) Γ) (RM.route (bad D b σ) Γ'))-1) ≤
      F.matchingMean (fun σ => Real.exp (8*(p.ηloc : ℝ)*Xab D RM p.R p.Rc Cch a b σ Γ Γ')-1)

/-- Lemma 7.13 (`lem:surgery-cross`): parts (1)–(3) and the generic instantiated form of (4). -/
def LemSurgeryCrossStatement (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (RM : RouteMap G Skel) (p : ComparisonData) : Prop :=
  LemSurgeryCrossPart1Statement G D RM ∧ LemSurgeryCrossPart2Statement G D F RM p ∧
    FiberCrossGroupStatement G D F RM p ∧ ExponentialInterpolationStatement

/-- Theorem 7.14 (`thm:surgery`), Steps 1–6: same-group fiber conclusion for given constants. -/
def SameGroupFiberHolds (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (RM : RouteMap G Skel) (p : ComparisonData)
    (εmax crec Cch : ℝ) (a : Grp) (Γ Γ' : Skel) : Prop :=
  (∀ (u v : LabeledRoute G D a), PairFinite D F RM u v Γ Γ') ∧
  (∑ u : LabeledRoute G D a, ∑ v : LabeledRoute G D a, signedPair D F RM u v Γ Γ') ≤
    sameGroupFactor εmax crec * F.matchingMean (fun σ =>
      Real.exp (2*εmax*encounter G p.R (RM.skelCells Γ) (RM.skelCells Γ') +
        2*crec*Astar RM p.Rc (vuln D a σ) Γ Γ')-1)
/-- Theorem 7.14 (`thm:surgery`), Steps 1–6, retaining the printed hypotheses.
as printed; false without 0 ≤ C_ch (see fidelity report F3).
This contract is left unproved and is not a writer node. -/
def FiberSameGroupStatement (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (RM : RouteMap G Skel) (p : ComparisonData) : Prop :=
  GoodFiber G D F RM p → ComparisonParameters p → BallBound G p.Rint p.Cint → p.R+2 ≤ p.Rc →
  ∀ (lam εmax crec Cch : ℝ), 1 ≤ lam → (D.M : ℝ) ≤ lam*D.mstar → 0 < εmax →
    Real.log 4 + Cch*εmax ≤ crec → epsilon D.mstar p.G lam p.ηloc ≤ εmax →
    ∀ (a : Grp) (Γ Γ' : Skel),
      (∀ σ : I ≃ J, H5c RM p.R p.Rc Cch Γ Γ' (vuln D a σ) (bad D a σ)) →
      SameGroupFiberHolds G D F RM p εmax crec Cch a Γ Γ'
/-- Theorem 7.14 (`thm:surgery`), Steps 1–6, corrected variant V2.
The added assumption C_ch ≥ 0 makes c_rec and the Step 6 denominator positive. -/
def FiberSameGroupStatementV2 (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (RM : RouteMap G Skel) (p : ComparisonData) : Prop :=
  GoodFiber G D F RM p → ComparisonParameters p → BallBound G p.Rint p.Cint → p.R+2 ≤ p.Rc →
  ∀ (lam εmax crec Cch : ℝ), 1 ≤ lam → (D.M : ℝ) ≤ lam*D.mstar → 0 < εmax → 0 ≤ Cch →
    Real.log 4 + Cch*εmax ≤ crec → epsilon D.mstar p.G lam p.ηloc ≤ εmax →
    ∀ (a : Grp) (Γ Γ' : Skel),
      (∀ σ : I ≃ J, H5c RM p.R p.Rc Cch Γ Γ' (vuln D a σ) (bad D a σ)) →
      0 < epsilon0 εmax crec ∧ SameGroupFiberHolds G D F RM p εmax crec Cch a Γ Γ'

/-- Theorem 7.14 (`thm:surgery`), Step 2: the signed fiber sum is bounded by the matching mean of Σ. -/
def FiberFourTermExpansionStatement (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (RM : RouteMap G Skel) (p : ComparisonData) : Prop :=
  GoodFiber G D F RM p → ComparisonParameters p → BallBound G p.Rint p.Cint →
  ∀ (a : Grp) (Γ Γ' : Skel),
    (∀ (u v : LabeledRoute G D a), PairFinite D F RM u v Γ Γ') ∧
    (∑ u : LabeledRoute G D a, ∑ v : LabeledRoute G D a, signedPair D F RM u v Γ Γ') ≤
      F.matchingMean (fun σ => ∑ γ : ActiveRoute G D, ∑ γ' : ActiveRoute G D,
        routeSigma D RM p.R p.G p.ηloc a γ.toRoute γ'.toRoute σ Γ Γ')


/-- Chapter 7 (`sec:surgery`): all in-scope conclusions of the L3 node assembly.
The same-group component is V2; the faithful sign-gap contract remains separately visible. -/
def SurgeryAlgebraStatement (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (RM : RouteMap G Skel) (p : ComparisonData) : Prop :=
  LemSurgeryInsertionStatement G D F p ∧ LemSurgerySectorsStatement G D F p ∧
    LemSurgeryReverseStatement G D F RM p ∧ LemSurgeryEasyStatement G D F RM p ∧
    LemSurgeryFourStatement G D F RM p ∧ LemSurgeryExactStatement G D F RM p ∧
    LemSurgeryFieldsStatement G D ∧ LemSurgeryLabelsStatement G D RM ∧
    LemSurgeryCrossStatement G D F RM p ∧ FiberSameGroupStatementV2 G D F RM p ∧
    DensityL2Statement G D F RM p ∧ ReverseDensityStatement F

end SFLean.Surgery
