module

public import SFLean.Full.Torus.SamplingNodes
public import SFLean.Full.Routes.ConsumerBridge
public import SFLean.Statements.SkeletonB.Surgery
public import SFLean.Proofs.Skeleton.P5
public import SFLean.Proofs.Skeleton.GroupsArithmetic
public import SFLean.Proofs.Skeleton.TemperatureCount
public import SFLean.Proofs.Skeleton.ChiArithmetic

@[expose] public section

/-! Data-only choice stages; all requirements are separate Props, P:3897–3932. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Torus
open SFLean.Full.Defs.Paths

structure RouteChoice where
  rc : SFLean.Skeleton.RouteConstants
  εmax : ℝ
  crec : ℝ
  pmax : ℝ
  p1 : ℝ
def surgeryRC (c : RouteChoice) : SFLean.SkeletonB.RouteConstants :=
  ⟨c.rc.K0,c.rc.κ,c.rc.p0,c.rc.Cacc,c.rc.Cch,c.rc.penv,c.rc.Cfin⟩
def RouteBounds (c : RouteChoice) : Prop :=
  0 < c.εmax ∧ 0 < c.pmax ∧ c.pmax < 1/2 ∧ 0 < c.p1 ∧ c.p1 < c.pmax/2 ∧
  0 < c.rc.κ ∧ c.εmax ≤ c.rc.κ/4 ∧ 0 ≤ c.rc.Cch ∧ 0 ≤ c.rc.Cacc ∧
  Real.log 4+c.rc.Cch*c.εmax+1 < c.crec ∧
  c.pmax ≤ c.rc.p0 ∧ c.rc.Cacc*c.pmax ≤ 1/2 ∧
  c.pmax ≤ c.rc.penv (2*c.crec) ∧ 2*c.pmax ≤ c.rc.penv c.rc.crossExponent ∧
  (∀ c' ≥ 0, 1 ≤ c.rc.Cfin c') ∧ 123 ≤ c.rc.R ∧ c.rc.R+2 ≤ c.rc.Rc
def RouteSource (c : RouteChoice) : Prop :=
  ∀ K (hK : 20 ≤ K),
    letI : NeZero K := ⟨by omega⟩
    SFLean.Skeleton.H5 (SFLean.Full.Routes.windingModel K)
      (SFLean.Full.Routes.allTorus K) K c.rc
structure ThermalChoice extends RouteChoice where
  sc : SFLean.Skeleton.Spatial
  H : ℝ
  t : Duration
  D0 : ℝ
  Ct : ℝ
def usefulFraction (c : ThermalChoice) : ℝ := SFLean.Skeleton.qu c.sc.ℓ c.H
def lambda0 (c : ThermalChoice) : ℝ := 8/usefulFraction c
def ThermalBounds (c : ThermalChoice) : Prop :=
  RouteBounds c.toRouteChoice ∧ c.sc.Basic ∧ 0 < c.H ∧ c.sc.ℓ ≤ c.H ∧
  c.t.val ≤ 1 ∧ 2 < c.D0 ∧ 0 < c.Ct ∧ 0 < usefulFraction c ∧ usefulFraction c ≤ 1
def ThermalGuarantees (c : ThermalChoice) : Prop :=
  TorusJointAt c.sc c.p1 c.H c.t.val c.D0 ∧
  (∀ p, standing p → p.sc = c.sc → p.t = c.t → c.D0 ≤ D p → UsefulAt p c.H) ∧
  (∀ p, standing p → p.sc = c.sc → p.t = c.t → OneOpponentAt p c.Ct ∧ InsertionAt p c.Ct)
structure GroupChoice extends ThermalChoice where
  M : ℕ
def threshold (c : GroupChoice) : ℕ := SFLean.Skeleton.mstar (usefulFraction c.toThermalChoice) c.M
def groupBase (c : GroupChoice) : ℝ := c.p1+Real.exp (-usefulFraction c.toThermalChoice*c.M/8)
def crossBase (c : GroupChoice) : ℝ := c.p1+2*Real.exp (-usefulFraction c.toThermalChoice*c.M/8)
def GroupBounds (c : GroupChoice) : Prop :=
  ThermalBounds c.toThermalChoice ∧ 16 ≤ usefulFraction c.toThermalChoice*c.M ∧
  Real.exp (-usefulFraction c.toThermalChoice*c.M/8) < c.pmax/2 ∧
  SFLean.Skeleton.C1 (SFLean.Skeleton.massRatio c.t.val) (lambda0 c.toThermalChoice) /
    (threshold c : ℝ) < c.εmax/2
structure Choices extends GroupChoice where
  Dmin : ℝ
  K0 : ℕ
def Csharp (c : GroupChoice) : ℝ :=
  4*(247^3 : ℝ)*c.Ct*(c.M*SFLean.SkeletonB.Cstar (surgeryRC c.toRouteChoice) c.εmax c.crec +
    SFLean.SkeletonB.Ccross (surgeryRC c.toRouteChoice))
def groups (c : GroupChoice) (d : ℝ) : ℕ := SFLean.Skeleton.mGroups (247^3) c.M c.Ct d
def choiceMatches (c : GroupChoice) (p : SlabParams) : Prop :=
  p.sc = c.sc ∧ p.t = c.t ∧ p.M = c.M ∧ p.m = groups c (D p)
def ChoiceBounds (c : Choices) : Prop :=
  GroupBounds c.toGroupChoice ∧ c.D0 ≤ c.Dmin ∧ 2 < c.Dmin ∧ 2000 ≤ c.K0 ∧
  c.rc.K0 ≤ c.K0 ∧ 0 < Csharp c.toGroupChoice ∧
  c.sc.α0/(16*Real.log c.Dmin) ≤ 1/4 ∧
  (2*(247^3 : ℝ)*c.M*c.Ct)^4 ≤ c.Dmin ∧
  1/(c.sc.ℓ*(247^3 : ℝ)*c.Ct) ≤ c.Dmin^(3/4 : ℝ) ∧
  (∀ p, choiceMatches c.toGroupChoice p → 0 < p.N → c.Dmin ≤ D p →
    p.α ∈ Icc (c.sc.α0/2) (2*c.sc.α0) → localScales p) ∧
  (∀ d ≥ c.Dmin, 8*(4*(247^3 : ℝ)*c.Ct*d^(-1/4 : ℝ)) ≤
    min (c.εmax/2) c.rc.theta)
def Prepared (c : Choices) : Prop :=
  ChoiceBounds c ∧ ThermalGuarantees c.toThermalChoice ∧ RouteSource c.toRouteChoice
def c0 (c : Choices) : ℝ := c.sc.α0^3/(16*c.Dmin^2)
def c1 (c : Choices) : ℝ :=
  1/(16*Csharp c.toGroupChoice*(2*c.t.val)*c.sc.α0^(9/8 : ℝ))
def ScaledInput (c : Choices) (p : SlabParams) : Prop :=
  standing p ∧ choiceMatches c.toGroupChoice p ∧ c.Dmin ≤ D p ∧ c.K0 ≤ p.K.val ∧ jointBound p c.H c.p1

def RouteSelectionStatement : Prop :=
  SFLean.Full.Routes.H5PackageStatement → ∃ c : RouteChoice, RouteBounds c ∧ RouteSource c
def CertificateMonotonicityStatement : Prop :=
  ∀ p, 0 < D p → ∀ H H', H ≤ H' → ∀ v s, certificate p H v s → certificate p H' v s
def ThermalSelectionStatement (sc : SFLean.Skeleton.Spatial) : Prop :=
  sc.Basic → TorusSupplyStatement sc → DeterministicUsefulnessStatement sc →
  SlabInsertionStatement → CertificateMonotonicityStatement →
  ∀ rc : RouteChoice, RouteBounds rc →
    ∃ c : ThermalChoice, c.toRouteChoice = rc ∧ c.sc = sc ∧ ThermalBounds c ∧ ThermalGuarantees c
def GroupSelectionStatement : Prop :=
  ∀ c : ThermalChoice, ThermalBounds c →
    ∃ g : GroupChoice, g.toThermalChoice = c ∧ GroupBounds g

theorem group_selection : GroupSelectionStatement := by
  intro c hc
  rcases hc with ⟨hr,hsc,hH,hHℓ,ht,hD,hCt,hq,hq1⟩
  obtain ⟨M,hM,hTail,hErr⟩ := SFLean.Skeleton.p5_group_size_exists
    (usefulFraction c) c.pmax
    (SFLean.Skeleton.C1 (SFLean.Skeleton.massRatio c.t.val) (lambda0 c)) c.εmax
    hq hr.2.1 hr.1
  exact ⟨⟨c,M⟩,rfl,⟨hr,hsc,hH,hHℓ,ht,hD,hCt,hq,hq1⟩,hM,(by simpa only [neg_mul, neg_div] using hTail),hErr⟩

def LocalScaleThresholdStatement : Prop :=
  ∀ sc : SFLean.Skeleton.Spatial, sc.Basic → ∀ t : Duration, t.val ≤ 1 →
    ∃ D0 > 2, ∀ p, p.sc = sc → p.t = t → D0 ≤ D p →
      p.α ∈ Icc (sc.α0/2) (2*sc.α0) → localScales p
def DensitySelectionStatement : Prop :=
  LocalScaleThresholdStatement → ∀ g : GroupChoice, GroupBounds g →
    ∃ c : Choices, c.toGroupChoice = g ∧ ChoiceBounds c
def ParameterSelectionStatement (sc : SFLean.Skeleton.Spatial) : Prop :=
  TorusSupplyStatement sc → ∃ c : Choices, c.sc = sc ∧ Prepared c

theorem assemble_parameters (sc : SFLean.Skeleton.Spatial) (hsc : sc.Basic)
    (hroutes : SFLean.Full.Routes.H5PackageStatement) (hroute : RouteSelectionStatement)
    (huse : DeterministicUsefulnessStatement sc) (hins : SlabInsertionStatement)
    (hmono : CertificateMonotonicityStatement) (hthermal : ThermalSelectionStatement sc)
    (hscale : LocalScaleThresholdStatement) (hdensity : DensitySelectionStatement) :
    ParameterSelectionStatement sc := by
  intro hsupply
  obtain ⟨rc,hrc,hsource⟩ := hroute hroutes
  obtain ⟨tc,htc,hsc',hb,ht⟩ := hthermal hsc hsupply huse hins hmono rc hrc
  obtain ⟨gc,hgc,hgb⟩ := group_selection tc hb
  obtain ⟨c,hc,hcb⟩ := hdensity hscale gc hgb
  have he : c.toThermalChoice = tc := by
    change c.toGroupChoice.toThermalChoice = tc
    rw [hc,hgc]
  refine ⟨c,?_,hcb,?_,?_⟩
  · change c.toThermalChoice.sc = sc
    rw [he,hsc']
  · rw [he]
    exact ht
  · change RouteSource c.toThermalChoice.toRouteChoice
    rw [he,htc]
    exact hsource

end SFLean.Full.Torus
