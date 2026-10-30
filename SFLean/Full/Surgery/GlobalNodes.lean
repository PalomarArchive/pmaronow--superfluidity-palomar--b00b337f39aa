module

public import SFLean.Full.Surgery.FubiniNodes

@[expose] public section

/-! Final signed estimates, group expansion, acceptance and preservation. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace SFLean.Full.Surgery
open SFLean.SkeletonB
variable (S : SurgeryModel)

/-- Exact finite-pair expansion on a common conull set of exposed fibers. -/
def PairTransportStatement : Prop :=
  FixedFiberStatement S → S.MatchingLaws → GoodSetLaws S → S.ConstructionLaws →
  SFLean.Surgery.ComparisonParameters S.cmp →
  SFLean.Surgery.BallBound S.geom S.cmp.Rint S.cmp.Cint →
    ∀ᵐ e ∂S.ν, ∀ a b Γ Γ',
      Integrable (FiberCrossProduct S a b (Γ,Γ')) (S.cond e) ∧
      (∫ x, FiberCrossProduct S a b (Γ,Γ') x ∂S.cond e) =
        ∑ u : SFLean.Surgery.LabeledRoute S.geom (S.rows e) a,
        ∑ v : SFLean.Surgery.LabeledRoute S.geom (S.rows e) b,
          SFLean.Surgery.signedPair (S.rows e) (S.fiber e) S.router u v Γ Γ'

def crossEnvelope (Cch : ℝ) (a b : ℕ) (ΓΓ' : S.Skel × S.Skel) (x : S.X) : ℝ :=
  Real.exp (8*(S.cmp.ηloc : ℝ) *
    (SFLean.Surgery.encounter S.geom S.cmp.R
      (S.router.skelCells ΓΓ'.1) (S.router.skelCells ΓΓ'.2) +
     Cch * SFLean.Surgery.Astar S.router S.cmp.Rc
      (S.bad a x ∪ S.bad b x) ΓΓ'.1 ΓΓ'.2)) - 1

def CrossFiberEstimateStatement : Prop :=
  PairTransportStatement S → FixedFiberStatement S → CorrectedNumericsStatement S →
  ∀ r K p px lam εmax crec, 0 ≤ r.Cch → SurgeryInput S r K p px lam εmax crec →
  ∀ a ∈ Finset.Icc 1 S.m, ∀ b ∈ Finset.Icc 1 S.m, a ≠ b →
    ∀ᵐ e ∂S.ν, ∀ ΓΓ' : S.Skel × S.Skel,
      Integrable (crossEnvelope S r.Cch a b ΓΓ') (S.cond e) ∧
      (∫ x, FiberCrossProduct S a b ΓΓ' x ∂S.cond e) ≤
        ∫ x, crossEnvelope S r.Cch a b ΓΓ' x ∂S.cond e

/-- Apply the proved endpoint interpolation at theta = 8 eta_loc. -/
def CrossEndpointStatement : Prop :=
  EndpointMomentsStatement S → EnvironmentTransferStatement S →
  CorrectedNumericsStatement S → FixedFiberStatement S →
  ∀ r K p px lam εmax crec, 0 ≤ r.Cch → SurgeryInput S r K p px lam εmax crec →
  ∀ a ∈ Finset.Icc 1 S.m, ∀ b ∈ Finset.Icc 1 S.m, a ≠ b →
    Integrable (fun z : S.X × (S.Skel × S.Skel) =>
      crossEnvelope S r.Cch a b z.2 z.1) (S.μ.prod (S.skelLaw.prod S.skelLaw)) ∧
    (∫ z, crossEnvelope S r.Cch a b z.2 z.1
      ∂(S.μ.prod (S.skelLaw.prod S.skelLaw))) ≤ Ccross r*(S.cmp.ηloc : ℝ)/K

/-- Transport the signed fiber bound using the established global Fubini identity. -/
def CrossBoundStatement : Prop :=
  CrossFubiniStatementV2 S → CrossFiberEstimateStatement S → CrossEndpointStatement S →
  PairTransportStatement S → EndpointMomentsStatement S → EnvironmentTransferStatement S →
  CorrectedNumericsStatement S → FixedFiberStatement S → CrossIntegrationStatementV2 S

/-- Average completed kernels and expand the square as a finite double sum. -/
def GroupExpansionStatement : Prop :=
  JointConstructionStatement S → Step7StatementV2 S → Step8StatementV2 S

/-- The exposed coordinate is preserved even though the full law need not be invariant. -/
def PreservationStatement : Prop :=
  FixedFiberStatement S → S.MatchingLaws → GoodSetLaws S → S.ConstructionLaws →
    SFLean.Variance.Preserves S.μ S.exposed S.Q

def FinalDisintegrationStatement : Prop :=
  PreservationStatement S → FixedFiberStatement S → JointConstructionStatement S →
  Step8StatementV2 S → Part3Statement S

/-- Outgoing mass is identified after integrating away null unsupported states. -/
def AcceptanceMassStatement : Prop :=
  FixedFiberStatement S → S.MatchingLaws → GoodSetLaws S → S.ConstructionLaws →
  IsProbabilityMeasure S.skelLaw →
  (∀ (B : Finset S.Cell) (γ : Option (SFLean.Surgery.Route S.geom)),
    MeasurableSet {Γ | S.router.route B Γ = γ}) →
    ∀ a ∈ Finset.Icc 1 S.m,
      (∫⁻ x, S.qGroup a x Set.univ ∂S.μ) =
        (S.μ.prod S.skelLaw) {z | S.router.route (S.bad a z.1) z.2 ≠ none}

/-- H4 passes to the bad sets; H5(b) then controls rejection under the product law. -/
def AcceptanceBoundStatement : Prop :=
  AcceptanceMassStatement S → EnvironmentTransferStatement S → FixedFiberStatement S →
    Part2Statement S

end SFLean.Full.Surgery
