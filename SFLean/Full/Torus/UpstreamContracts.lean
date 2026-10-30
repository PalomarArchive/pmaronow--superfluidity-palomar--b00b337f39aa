module

public import SFLean.Full.Torus.Assembly
public import SFLean.Full.Challenge.CorrespondenceSCThermal
public import SFLean.Full.Challenge.CorrespondenceSCStiffnessOperators
public import SFLean.Full.Slabs.Adapter
public import SFLean.Full.Response.Challenge
public import SFLean.Full.ThermalLocal.Assembly
public import SFLean.Full.Surgery.Assembly

@[expose] public section

/-! Exact sibling contracts and the independent statement vocabulary. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Torus
open SFLean.Full.Defs.Paths

def spatialFromSpec (s : SFLean.Full.Challenge.Stiffness.SpatialData) : SFLean.Skeleton.Spatial :=
  ⟨s.alpha0,s.ell,s.theta,s.b,s.Creg⟩
def SpecNumericalBridgeStatement : Prop :=
  ∀ s, SFLean.Full.Challenge.Stiffness.NumericalLocalConditions s → (spatialFromSpec s).Basic
def SpecCertificateAgreementStatement : Prop :=
  ∀ s, SFLean.Full.Challenge.Stiffness.NumericalLocalConditions s →
  ∀ p, p.sc = spatialFromSpec s → 100 ≤ p.K.val → 2 < D p →
    p.α ∈ Icc (p.sc.α0/2) (2*p.sc.α0) →
    ∀ H v x, certificate p H v x ↔
      SFLean.Full.Challenge.Stiffness.Thermal.certificate (side p)
        (SFLean.Full.Challenge.Stiffness.localParameters s H (D p) p.α p.t.val) v x.2.2
def SpecSlabMarginalStatement : Prop :=
  ∀ p (h : 2*p.t.val < p.β.val),
    (ordinarySlab p).map (fun s => s.2.2) =
      SFLean.Full.Challenge.Stiffness.torusSlab p.N (side p) (r p) p.β p.t h
def SpecSupplyBridgeStatement : Prop :=
  SpecCertificateAgreementStatement → SpecSlabMarginalStatement →
    ∀ s, SFLean.Full.Challenge.Stiffness.NumericalLocalConditions s →
      SFLean.Full.Challenge.Stiffness.TorusJointSupply s → TorusSupplyStatement (spatialFromSpec s)
def ThermalLocalBridgeStatement : Prop :=
  SFLean.Full.ThermalLocal.LocalPackageStatement →
    ∀ s, SFLean.Full.Challenge.Stiffness.NumericalLocalConditions s →
      DeterministicUsefulnessStatement (spatialFromSpec s)
def ResponsePackageBridgeStatement : Prop :=
  SFLean.Full.Response.PollockCeperleyStatement → PollockCeperleyStatement
def SlabsLawAgreementStatement : Prop :=
  ∀ p, standing p →
    SFLean.Full.Slabs.oneSlabLaw (SFLean.Full.Slabs.torusGas p.N (side p) (r p)) p.β (slabDuration p) =
      ordinarySlab p
def SlabsVarianceBridgeStatement : Prop :=
  SFLean.Full.Slabs.PhysicalVarianceStatement → SlabsLawAgreementStatement →
    AllocationBorelStatement → ScaledNonemptyStatement → OneSlabAmplificationAdapterStatement
/-- The exact parametric construction target exported by ARCH-SGL. -/
def FamilySurgeryTargets : Prop :=
  ∀ (E C P G : Type) [MeasurableSpace E] [MeasurableSpace P] [MeasurableSpace G]
    [DecidableEq C] [MeasurableSpace (Finset C)] (D : SFLean.Full.Surgery.Family E C P G),
      D.GlobalTheoremStatement
def SurgeryAdapterFromFamilyStatement : Prop :=
  FamilySurgeryTargets → AdapterConstructionStatement
def CanonicalConstructionFromFamilyStatement : Prop :=
  FamilySurgeryTargets → CanonicalConstructionBridgeStatement
def SurgeryTheoremFromGlobalStatement : Prop :=
  FamilySurgeryTargets → SFLean.Full.Surgery.GlobalLeavesStatement →
    ∀ S, SFLean.SkeletonB.ThmSurgeryStatementV2 S
def PublicMeaning : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (T : SFLean.Full.Operators.Temperature),
    0 < N → 0 < a → configurationNonempty N L.val a →
      SFLean.Full.Challenge.Stiffness.TorusMeaning N L a T
def PublicMeaningBridgeStatement : Prop :=
  SFLean.Full.Operators.TorusHeatTraceStatement →
    SFLean.Full.Winding.ThmIdSubgaussianStatement → PollockCeperleyStatement → PublicMeaning
def PublicAsymptoticBridgeStatement : Prop :=
  PublicMeaning → ∀ α0 c₀ c₁, EventualHolds α0 c₀ c₁ → MainHolds α0 c₀ c₁ →
    SFLean.Full.Challenge.Stiffness.StiffnessAsymptoticStatement α0 c₀ c₁
def PublicUniformBridgeStatement : Prop :=
  PublicMeaning → ∀ α0 c₀ c₁, UniformHolds α0 c₀ c₁ →
    SFLean.Full.Challenge.Stiffness.StiffnessUniformStatement α0 c₀ c₁
def PublicCovarianceBridgeStatement : Prop :=
  SFLean.Full.Winding.ThmIdSubgaussianStatement → WeakVarianceTransferConclusion →
    ∀ α0 c₀ c₁, EventualHolds α0 c₀ c₁ → LowerCovarianceHolds α0 c₀ c₁ →
      SFLean.Full.Challenge.Stiffness.WindingLimitStatement α0 c₀ c₁
def PublicUpperBridgeStatement : Prop :=
  SFLean.Full.Winding.ThmIdSubgaussianStatement → SFLean.Full.Winding.CorIdTailsStatement →
    SFLean.Full.Challenge.Stiffness.ScaledMGFStatement ∧
      SFLean.Full.Challenge.Stiffness.UniformWindingMomentsStatement

theorem assemble_public_challenge
    (hlocal : ∀ s, SFLean.Full.Challenge.Stiffness.NumericalLocalConditions s →
      HeadlineStatement (spatialFromSpec s))
    (hevents : SpecCertificateAgreementStatement) (hmarginal : SpecSlabMarginalStatement)
    (hsupply : SpecSupplyBridgeStatement)
    (hwind : SFLean.Full.Winding.ThmIdSubgaussianStatement)
    (htails : SFLean.Full.Winding.CorIdTailsStatement)
    (hweak : WeakVarianceTransferConclusion) (hmeaning : PublicMeaning)
    (hasym : PublicAsymptoticBridgeStatement) (huniform : PublicUniformBridgeStatement)
    (hcov : PublicCovarianceBridgeStatement) (hupper : PublicUpperBridgeStatement) :
    SFLean.Full.Challenge.Stiffness.StiffnessChallengeStatement := by
  intro s hn hs
  obtain ⟨c₀,hc₀,c₁,hc₁,hgap,hu,he,hm,hl⟩ := hlocal s hn (hsupply hevents hmarginal s hn hs)
  exact ⟨c₀,c₁,hc₀,hc₁,hgap,hasym hmeaning _ _ _ he hm,huniform hmeaning _ _ _ hu,
    (hupper hwind htails).1,(hupper hwind htails).2,hcov hwind hweak _ _ _ he hl⟩

end SFLean.Full.Torus
