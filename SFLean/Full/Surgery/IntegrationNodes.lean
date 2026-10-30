module

public import SFLean.Full.Surgery.KernelNodes

@[expose] public section

/-! Skeleton integration, unconditional environment laws and one-group L² control. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace SFLean.Full.Surgery
open SFLean.SkeletonB

variable (S : SurgeryModel)

/-- The per-E L² bound is integrated over skeletons, with no uniformity in E. -/
def FiberMixtureStatement : Prop :=
  JointConstructionStatement S → FixedFiberStatement S → Step1IntegrationStatement S

/-- Integrate the proved signed same-group estimate before an upper bound. -/
def SameGroupIntegrationStatement : Prop :=
  Step1IntegrationStatement S → FixedFiberStatement S → Step6IntegrationStatementV2 S

/-- Pushforward of a random finite environment, including the independent product law. -/
def EnvironmentTransferStatement : Prop :=
  S.MatchingLaws → ∀ (V : S.X → Finset S.Cell), Measurable V →
  (∀ x, V x ⊆ S.active) → ∀ p : ℝ,
  (∀ F : Finset S.Cell, S.μ {x | F ⊆ V x} ≤ ENNReal.ofReal (p ^ F.card)) →
    Prescribed S (S.μ.map V) p ∧ IsProbabilityMeasure (S.μ.map V) ∧
    ∀ f : Finset S.Cell × (S.Skel × S.Skel) → ℝ≥0∞, Measurable f →
      (∫⁻ z, f (V z.1,z.2) ∂(S.μ.prod (S.skelLaw.prod S.skelLaw))) =
      ∫⁻ z, f z ∂((S.μ.map V).prod (S.skelLaw.prod S.skelLaw))

def environmentMoment (V : S.X → Finset S.Cell) (ε c : ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (Real.exp
    (ε * SFLean.Surgery.encounter S.geom S.cmp.R
      (S.router.skelCells z.2.1) (S.router.skelCells z.2.2) +
     c * SFLean.Surgery.Astar S.router S.cmp.Rc (V z.1) z.2.1 z.2.2))
    ∂(S.μ.prod (S.skelLaw.prod S.skelLaw))

/-- H5 is used on unconditional environments, after E has been integrated. -/
def EndpointMomentsHolds (r : RouteConstants) (K : ℕ) (εmax crec : ℝ) : Prop :=
  0 ≤ r.Cfin (2*crec) ∧ 0 ≤ r.Cfin (SFLean.Surgery.cCross r.κ r.Cch) ∧
  (∀ a ∈ Finset.Icc 1 S.m,
    environmentMoment S (S.vulnerable a) (2*εmax) (2*crec) ≤
      ENNReal.ofReal (1+r.Cfin (2*crec)/K)) ∧
  ∀ a ∈ Finset.Icc 1 S.m, ∀ b ∈ Finset.Icc 1 S.m, a ≠ b →
    environmentMoment S (fun x => S.bad a x ∪ S.bad b x)
      (SFLean.Surgery.thetaCross r.κ r.Cch) (SFLean.Surgery.cCross r.κ r.Cch) ≤
        ENNReal.ofReal (1+r.Cfin (SFLean.Surgery.cCross r.κ r.Cch)/K)

/-- Positivity of the constants is a consequence of the probability moment bound. -/
def EndpointMomentsStatement : Prop :=
  EnvironmentTransferStatement S → CorrectedNumericsStatement S →
  ∀ r K p px lam εmax crec, 0 ≤ r.Cch → SurgeryInput S r K p px lam εmax crec →
    EndpointMomentsHolds S r K εmax crec

/-- Exact χ² gluing precedes the unconditional small-divergence estimate. -/
def GroupGluingHolds : Prop :=
  ∀ a ∈ Finset.Icc 1 S.m,
    S.μ.bind (S.QGroup a) = S.μ.withDensity (S.groupDensity a) ∧
    S.μ.bind (S.QGroup a) ≪ S.μ ∧
    SFLean.Variance.chiSq (S.μ.bind (S.QGroup a)) S.μ =
      ∫⁻ e, SFLean.Variance.chiSq ((S.cond e).bind (S.QGroup a)) (S.cond e) ∂S.ν

def GroupGluingStatement : Prop :=
  JointConstructionStatement S → Step1IntegrationStatement S → FixedFiberStatement S →
  ∀ r K p px lam εmax crec, 0 ≤ r.Cch → SurgeryInput S r K p px lam εmax crec →
    GroupGluingHolds S

/-- Numerical one-group bound; its nonnegative right side is retained explicitly. -/
def OneGroupBoundHolds (r : RouteConstants) (K : ℕ) (εmax crec : ℝ) : Prop :=
  0 ≤ Cstar r εmax crec ∧ ∀ a ∈ Finset.Icc 1 S.m,
    SFLean.Variance.chiSq (S.μ.bind (S.QGroup a)) S.μ ≤
      ENNReal.ofReal (Cstar r εmax crec/K)

def OneGroupBoundStatement : Prop :=
  GroupGluingStatement S → Step6IntegrationStatementV2 S → EndpointMomentsStatement S →
  EnvironmentTransferStatement S → CorrectedNumericsStatement S →
  JointConstructionStatement S → Step1IntegrationStatement S → FixedFiberStatement S →
  ∀ r K p px lam εmax crec, 0 ≤ r.Cch → SurgeryInput S r K p px lam εmax crec →
    OneGroupBoundHolds S r K εmax crec

/-- Finite χ² gives L², normalization, real diagonal integrals and their bound. -/
def NormalizedGroupsHolds (r : RouteConstants) (K : ℕ)
    (p px lam εmax crec : ℝ) : Prop :=
  Step7Holds S r K p px lam εmax crec ∧
  ∀ a ∈ Finset.Icc 1 S.m,
    Integrable (CrossProduct S a a) S.μ ∧
      (∫ x, CrossProduct S a a x ∂S.μ) ≤ Cstar r εmax crec/K

def NormalizeGroupsStatement : Prop :=
  GroupGluingStatement S → OneGroupBoundStatement S →
  Step6IntegrationStatementV2 S → EndpointMomentsStatement S →
  EnvironmentTransferStatement S → CorrectedNumericsStatement S →
  JointConstructionStatement S → Step1IntegrationStatement S → FixedFiberStatement S →
  ∀ r K p px lam εmax crec, 0 ≤ r.Cch → SurgeryInput S r K p px lam εmax crec →
    NormalizedGroupsHolds S r K p px lam εmax crec

end SFLean.Full.Surgery
