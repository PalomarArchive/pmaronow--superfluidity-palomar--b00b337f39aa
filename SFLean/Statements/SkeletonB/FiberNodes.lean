module

public import SFLean.Statements.SkeletonB.Surgery

@[expose] public section

/-! # Theorem 7.14 (`thm:surgery`): fixed-fiber nodes for Steps 1–6
These definitions keep the L3 contracts literally, rather than restating their estimates.
The new Step 4–5 event refinements supplement L3's combined Steps 3–6 output.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace SFLean.SkeletonB

/-- Definition 7.5 (`def:surgery-move`): existence of a Borel universal good-fiber set.
New descriptive-set obligation, preceding the chosen-set ConstructionLaws. -/
def GoodFiberSelectionStatement (S : SurgeryModel) : Prop :=
  S.MatchingLaws → S.AnalyticLaws →
  (∀ E, Surgery.H5a (S.rows E) S.router) →
    ∃ B : Set S.Exp, MeasurableSet B ∧ S.ν B = 1 ∧
      ∀ E ∈ B, Surgery.GoodFiber S.geom (S.rows E) (S.fiber E) S.router S.cmp
/-- Theorem 7.14 (`thm:surgery`), Step 1: literally L3 reverse_density_final at every E. -/
def Step1ReverseStatement (S : SurgeryModel) : Prop :=
  ∀ E, Surgery.ReverseDensityStatement (S.fiber E)
/-- Theorem 7.14 (`thm:surgery`), Step 1: literally L3 density_l2_final at every E. -/
def Step1L2Statement (S : SurgeryModel) : Prop :=
  ∀ E, Surgery.DensityL2Statement S.geom (S.rows E) (S.fiber E) S.router S.cmp
/-- Theorem 7.14 (`thm:surgery`), Step 1: literally L3 lem_surgery_reverse_final. -/
def Step1LikelihoodStatement (S : SurgeryModel) : Prop :=
  ∀ E, Surgery.LemSurgeryReverseStatement S.geom (S.rows E) (S.fiber E) S.router S.cmp
/-- Theorem 7.14 (`thm:surgery`), Step 2 (`eq:surgery-step2`):
L3 FiberFourTermExpansionStatement, available from the proved B13 node. -/
def Step2Statement (S : SurgeryModel) : Prop :=
  ∀ E, Surgery.FiberFourTermExpansionStatement S.geom (S.rows E) (S.fiber E) S.router S.cmp
/-- Theorem 7.14 (`thm:surgery`), Step 3: L3 IndicatorStabilityStatement, from A9.
The universal arbitrary-subset quantifiers in (H5)(c)(iii+) are retained by L3. -/
def Step3Statement (S : SurgeryModel) : Prop :=
  ∀ E, Surgery.IndicatorStabilityStatement S.geom (S.rows E) S.router
/-- Theorem 7.14 (`thm:surgery`), Steps 4–5: pointwise route sum used on both events. -/
def RouteSum (S : SurgeryModel) (E : S.Exp) (a : ℕ) (σ : S.I E ≃ S.J E)
    (Γ Γ' : S.Skel) : ℝ :=
  ∑ γ : Surgery.ActiveRoute S.geom (S.rows E),
  ∑ γ' : Surgery.ActiveRoute S.geom (S.rows E),
    Surgery.routeSigma (S.rows E) S.router S.cmp.R S.cmp.G S.cmp.ηloc
      a γ.toRoute γ'.toRoute σ Γ Γ'
/-- Theorem 7.14 (`thm:surgery`), Steps 4–5: common exceptional-encounter envelope. -/
def EventEnvelope (S : SurgeryModel) (E : S.Exp) (a : ℕ) (σ : S.I E ≃ S.J E)
    (Γ Γ' : S.Skel) (εmax crec : ℝ) : ℝ :=
  let J := Surgery.encounter S.geom S.cmp.R (S.router.skelCells Γ) (S.router.skelCells Γ')
  let A := Surgery.Astar S.router S.cmp.Rc (Surgery.vuln (S.rows E) a σ) Γ Γ'
  if 1 ≤ J+A then 2*Real.exp (εmax*J+crec*A) else 0
/-- Theorem 7.14 (`thm:surgery`), Steps 4–5: common premises for the event refinements. -/
def EventPremises (S : SurgeryModel) (E : S.Exp) (r : RouteConstants)
    (lam εmax crec : ℝ) (a : ℕ) (σ : S.I E ≃ S.J E) (Γ Γ' : S.Skel) : Prop :=
  Surgery.GeomLaws S.geom ∧ Surgery.RowLaws (S.rows E) ∧
  Surgery.H5a (S.rows E) S.router ∧ 1 ≤ S.cmp.R ∧ S.cmp.R+2 ≤ S.cmp.Rc ∧
  1 ≤ S.cmp.G ∧ 1 ≤ lam ∧ (S.M : ℝ) ≤ lam*S.mst ∧
  (S.rows E).M = S.M ∧ (S.rows E).mstar = S.mst ∧
  (S.cmp.ηloc : ℝ) ≤ 1/2 ∧ 0 < εmax ∧ 0 ≤ r.Cch ∧
  Real.log 4+r.Cch*εmax ≤ crec ∧
  Surgery.epsilon S.mst S.cmp.G lam S.cmp.ηloc ≤ εmax ∧
  Surgery.H5c S.router S.cmp.R S.cmp.Rc r.Cch Γ Γ'
    (Surgery.vuln (S.rows E) a σ) (Surgery.bad (S.rows E) a σ)
/-- Theorem 7.14 (`thm:surgery`), Step 4: zero approached components.
New event refinement; L3's A10 proof already contains this calculation. -/
def Step4Statement (S : SurgeryModel) : Prop :=
  ∀ E r lam εmax crec a σ Γ Γ', EventPremises S E r lam εmax crec a σ Γ Γ' →
    Surgery.Astar S.router S.cmp.Rc (Surgery.vuln (S.rows E) a σ) Γ Γ' = 0 →
      RouteSum S E a σ Γ Γ' ≤ EventEnvelope S E a σ Γ Γ' εmax crec
/-- Theorem 7.14 (`thm:surgery`), Step 5: at least one approached component.
New event refinement; requires the nonnegative C_ch correction explicitly. -/
def Step5Statement (S : SurgeryModel) : Prop :=
  ∀ E r lam εmax crec a σ Γ Γ', EventPremises S E r lam εmax crec a σ Γ Γ' →
    1 ≤ Surgery.Astar S.router S.cmp.Rc (Surgery.vuln (S.rows E) a σ) Γ Γ' →
      RouteSum S E a σ Γ Γ' ≤ EventEnvelope S E a σ Γ Γ' εmax crec
/-- Theorem 7.14 (`thm:surgery`), Step 6: literally L3 fiber_same_group_final (V2). -/
def Step6Statement (S : SurgeryModel) : Prop :=
  ∀ E, Surgery.FiberSameGroupStatementV2 S.geom (S.rows E) (S.fiber E) S.router S.cmp
/-- Theorem 7.14 (`thm:surgery`), Steps 1–6, printed sign branch.
Blocked record: L3 does not prove FiberSameGroupStatement without a sign.
The scalar obstruction alone does not establish a counterexample to its complete hypotheses. -/
def PrintedSignStatement (S : SurgeryModel) : Prop :=
  ∀ E, Surgery.FiberSameGroupStatement S.geom (S.rows E) (S.fiber E) S.router S.cmp
/-- Theorem 7.14 (`thm:surgery`), Step 8: literally L3 fiber_cross_group_final. -/
def CrossFiberStatement (S : SurgeryModel) : Prop :=
  ∀ E, Surgery.FiberCrossGroupStatement S.geom (S.rows E) (S.fiber E) S.router S.cmp
/-- Lemma 7.13 (`lem:surgery-cross`): literally L3 signed_bochner_final. -/
def SignedBochnerStatement (S : SurgeryModel) : Prop :=
  ∀ E, Surgery.SignedBochnerStatement S.geom (S.rows E) (S.fiber E) S.router S.cmp
/-- Lemma 5.3 (`lem:var-mixture`): literally L2 lem_var_mixture_final. -/
def MixtureStatement : Prop := Variance.LemVarMixtureStatement
/-- Lemma 5.4 (`lem:var-fibers`): literally L2 lem_var_fibers_core_final. -/
def FiberDivergenceStatement : Prop := Variance.LemVarFibersCoreStatement
/-- Theorem 7.14 (`thm:surgery`), Step 7: literally L2 lem_var_fibers_gluing_final. -/
def FiberGluingStatement : Prop := Variance.LemVarFibersGluingStatement
end SFLean.SkeletonB
