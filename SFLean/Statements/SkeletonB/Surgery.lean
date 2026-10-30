module

public import SFLean.Statements.SkeletonB.Model

@[expose] public section

/-! # Theorem 7.14 (`thm:surgery`): printed and corrected contracts
The scale is generic, including the inner-cube scale in the container application.
The printed sign gap is retained in V1; V2 adds exactly 0 ≤ C_ch.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace SFLean.SkeletonB

/-- Definition 7.5 (`def:surgery-move`): the chosen Borel conull set with universal path laws. -/
def GoodSetLaws (S : SurgeryModel) : Prop :=
  MeasurableSet S.good ∧ S.ν S.good = 1 ∧
  ∀ E ∈ S.good, Surgery.GoodFiber S.geom (S.rows E) (S.fiber E) S.router S.cmp

/-- Theorem 7.14 (`thm:surgery`): its numerical restrictions, with sign as printed.
Positive K records the geometric scale needed by its displayed divisions.
No positivity of c_rec or the Step 6 denominator has been inserted here. -/
def SurgeryNumerics (S : SurgeryModel) (r : RouteConstants) (K : ℕ)
    (p px lam εmax crec : ℝ) : Prop :=
  0 < K ∧ r.K0 ≤ K ∧ p ∈ Set.Icc 0 1 ∧ px ∈ Set.Icc 0 1 ∧
  1 ≤ lam ∧ (S.M : ℝ) ≤ lam*S.mst ∧ 0 < εmax ∧ εmax ≤ r.κ/4 ∧
  Real.log 4 + r.Cch*εmax ≤ crec ∧
  p ≤ min r.p0 (r.penv (2*crec)) ∧ px ≤ r.penv (Surgery.cCross r.κ r.Cch) ∧
  Surgery.epsilon S.mst S.cmp.G lam S.cmp.ηloc ≤ εmax ∧
  8*(S.cmp.ηloc : ℝ) ≤ Surgery.thetaCross r.κ r.Cch

/-- Theorem 7.14 (`thm:surgery`): all standing matching, route and construction premises. -/
def SurgeryInput (S : SurgeryModel) (r : RouteConstants) (K : ℕ)
    (p px lam εmax crec : ℝ) : Prop :=
  S.MatchingLaws ∧ S.AnalyticLaws ∧ S.H4 p ∧ S.H4plus px ∧ H5 S r K ∧
  GoodSetLaws S ∧ S.ConstructionLaws ∧ SurgeryNumerics S r K p px lam εmax crec

/-- Theorem 7.14 (`thm:surgery`): C_* with precisely its printed dependencies. -/
def Cstar (r : RouteConstants) (εmax crec : ℝ) : ℝ :=
  Surgery.sameGroupFactor εmax crec * r.Cfin (2*crec)
/-- Theorem 7.14 (`thm:surgery`): C_× with precisely its printed dependencies. -/
def Ccross (r : RouteConstants) : ℝ :=
  8*r.Cfin (Surgery.cCross r.κ r.Cch) / Surgery.thetaCross r.κ r.Cch
/-- Theorem 7.14(1) (`eq:surgery-main`): divergence and L² density under μ.
The finite divergence is compared in the reals, retaining a signed right side. -/
def SurgeryPart1Holds (S : SurgeryModel) (r : RouteConstants) (K : ℕ)
    (εmax crec : ℝ) : Prop :=
  S.μ.bind S.Q ≪ S.μ ∧
  MemLp (fun x => ((S.μ.bind S.Q).rnDeriv S.μ x).toReal) 2 S.μ ∧
  Variance.chiSq (S.μ.bind S.Q) S.μ < ∞ ∧
  (Variance.chiSq (S.μ.bind S.Q) S.μ).toReal ≤
    Cstar r εmax crec / ((S.m : ℝ)*K) +
      (1-1/(S.m : ℝ))*Ccross r*(S.cmp.ηloc : ℝ)/K
/-- Theorem 7.14(2) (`thm:surgery`): group and total acceptance, with the product law named. -/
def SurgeryPart2Holds (S : SurgeryModel) (r : RouteConstants) (p : ℝ) : Prop :=
  (∀ a ∈ Finset.Icc 1 S.m,
    (∫⁻ x, S.qGroup a x Set.univ ∂S.μ) =
      (S.μ.prod S.skelLaw) {z | S.router.route (S.bad a z.1) z.2 ≠ none} ∧
    ENNReal.ofReal (1-r.Cacc*p) ≤ ∫⁻ x, S.qGroup a x Set.univ ∂S.μ) ∧
  ENNReal.ofReal (1-r.Cacc*p) ≤ ∫⁻ x, S.averageAccepted x Set.univ ∂S.μ
/-- Theorem 7.14(3) (`thm:surgery`): preservation and exact ν-fiber divergence identity. -/
def SurgeryPart3Holds (S : SurgeryModel) : Prop :=
  Variance.Preserves S.μ S.exposed S.Q ∧
  Variance.chiSq (S.μ.bind S.Q) S.μ =
    ∫⁻ E, Variance.chiSq ((S.cond E).bind S.Q) (S.cond E) ∂S.ν
/-- Theorem 7.14 (`thm:surgery`), as printed, with no added sign on C_ch.
Blocked record: its Step 6 denominator need not be positive as written.
The scalar obstruction alone does not establish a full theorem counterexample. -/
def ThmSurgeryStatement (S : SurgeryModel) : Prop :=
  ∀ (r : RouteConstants) (K : ℕ) (p px lam εmax crec : ℝ),
    SurgeryInput S r K p px lam εmax crec →
      SurgeryPart1Holds S r K εmax crec ∧ SurgeryPart2Holds S r p ∧ SurgeryPart3Holds S
/-- Theorem 7.14 (`thm:surgery`), V2: exactly the separate C_ch ≥ 0 correction.
L3 fiber_same_group_final supplies the corresponding V2 fiber contract. -/
def ThmSurgeryStatementV2 (S : SurgeryModel) : Prop :=
  ∀ (r : RouteConstants) (K : ℕ) (p px lam εmax crec : ℝ),
    0 ≤ r.Cch → SurgeryInput S r K p px lam εmax crec →
      SurgeryPart1Holds S r K εmax crec ∧ SurgeryPart2Holds S r p ∧ SurgeryPart3Holds S
end SFLean.SkeletonB
