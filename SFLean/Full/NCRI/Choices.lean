module

public import SFLean.Full.NCRI.LocalNodes
public import SFLean.Full.NCRI.RouteInputs
public import SFLean.Statements.SkeletonB.Surgery

@[expose] public section

/-! Data-only parameter stages. Every numerical and physical requirement is a separate Prop. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.NCRI

structure RouteChoice where
  constants : SFLean.Skeleton.RouteConstants
  epsilon : ℝ
  reconstruction : ℝ
  pmax : ℝ
  p1 : ℝ
def surgeryConstants (c : RouteChoice) : SFLean.SkeletonB.RouteConstants :=
  ⟨c.constants.K0,c.constants.κ,c.constants.p0,c.constants.Cacc,c.constants.Cch,
    c.constants.penv,c.constants.Cfin⟩
def routeRanges (c : RouteChoice) : Prop :=
  0 < c.epsilon ∧ 0 < c.pmax ∧ c.pmax < 1/2 ∧ 0 < c.p1 ∧ c.p1 < c.pmax/2 ∧
  0 < c.constants.κ ∧ c.epsilon ≤ c.constants.κ/4 ∧ 0 ≤ c.constants.Cch ∧ 0 ≤ c.constants.Cacc ∧
  Real.log 4+c.constants.Cch*c.epsilon+1 < c.reconstruction ∧
  c.pmax ≤ c.constants.p0 ∧ c.constants.Cacc*c.pmax ≤ 1/2 ∧
  c.pmax ≤ c.constants.penv (2*c.reconstruction) ∧
  2*c.pmax ≤ c.constants.penv c.constants.crossExponent ∧
  (∀ b ≥ 0, 1 ≤ c.constants.Cfin b) ∧ 123 ≤ c.constants.R ∧ c.constants.R+2 ≤ c.constants.Rc
def routeSource (c : RouteChoice) : Prop :=
  ∀ H : ℕ, 2^14 ≤ H → ∀ x : SFLean.Full.Routes.Vertex,
    SFLean.Skeleton.H5 (SFLean.Full.Routes.areaModel H x) (SFLean.Full.Routes.cubeCells H x) H c.constants
structure ThermalChoice extends RouteChoice where
  H : ℝ
  t : Duration
  D0 : ℝ
  Ct : ℝ
def usefulFraction (s : Spatial) (c : ThermalChoice) : ℝ := 9*s.ell/(20*c.H)
def lambda0 (s : Spatial) (c : ThermalChoice) : ℝ := 8/usefulFraction s c
def massRatio (t : ℝ) : ℝ := (2*(8*Real.pi*t) ^ (-(3/2) : ℝ)/lowerRowMass t)^3
def thermalRanges (s : Spatial) (c : ThermalChoice) : Prop :=
  routeRanges c.toRouteChoice ∧ bridgeSpatial s ∧ 0 < c.H ∧ s.ell ≤ c.H ∧
  c.t.val ≤ 1 ∧ 2 < c.D0 ∧ 0 < c.Ct ∧ 0 < usefulFraction s c ∧ usefulFraction s c ≤ 1
def thermalGuarantees (s : Spatial) (c : ThermalChoice) : Prop :=
  jointAt s c.p1 c.H c.t.val c.D0 ∧ deterministicSupply s c.H c.t.val c.D0 ∧
  ∀ p : Local.Parameters, Local.standing p → p.spatial = s → p.t = c.t → c.D0 ≤ Local.D p →
    Local.oneOpponent p c.Ct ∧ Local.insertion p c.Ct
structure GroupChoice extends ThermalChoice where
  M : ℕ
def badThreshold (s : Spatial) (c : GroupChoice) : ℕ := ⌊usefulFraction s c.toThermalChoice*c.M/4⌋₊
def groupBase (s : Spatial) (c : GroupChoice) : ℝ := c.p1+Real.exp (-usefulFraction s c.toThermalChoice*c.M/8)
def crossBase (s : Spatial) (c : GroupChoice) : ℝ := c.p1+2*Real.exp (-usefulFraction s c.toThermalChoice*c.M/8)
def groupRanges (s : Spatial) (c : GroupChoice) : Prop :=
  thermalRanges s c.toThermalChoice ∧ 16 ≤ usefulFraction s c.toThermalChoice*c.M ∧
  Real.exp (-usefulFraction s c.toThermalChoice*c.M/8) < c.pmax/2 ∧
  SFLean.Surgery.C1 (massRatio c.t.val) (lambda0 s c.toThermalChoice)/(badThreshold s c : ℝ) < c.epsilon/2
def comparisonConstant (c : GroupChoice) : ℝ :=
  4*(247^3 : ℝ)*c.Ct*(c.M*SFLean.SkeletonB.Cstar (surgeryConstants c.toRouteChoice)
    c.epsilon c.reconstruction+SFLean.SkeletonB.Ccross (surgeryConstants c.toRouteChoice))
def groupCount (c : GroupChoice) (D : ℝ) : ℕ := ⌊D ^ (1/4 : ℝ)/(2*(247^3 : ℝ)*c.M*c.Ct)⌋₊
structure Choices extends GroupChoice where
  Dmin : ℝ
  H0 : ℕ
def choiceDuration (c : Choices) : Duration := ⟨2*c.t.val, mul_pos (by norm_num) c.t.property⟩
def densityRanges (s : Spatial) (c : Choices) : Prop :=
  groupRanges s c.toGroupChoice ∧ c.D0 ≤ c.Dmin ∧ 2 < c.Dmin ∧
  s.alpha0/(16*Real.log c.Dmin) ≤ 1/4 ∧ 0 < comparisonConstant c.toGroupChoice ∧
  2^14 ≤ c.H0 ∧ c.constants.K0 ≤ c.H0 ∧
  ∀ D ≥ c.Dmin,
    1 ≤ groupCount c.toGroupChoice D ∧ (groupCount c.toGroupChoice D : ℝ)*c.M ≤ s.ell*D/2 ∧
    (247^3 : ℝ)*groupCount c.toGroupChoice D*c.M*c.Ct*D ^ (-(1/4) : ℝ) ≤ 1/2 ∧
    SFLean.Surgery.epsilon (badThreshold s c.toGroupChoice) (massRatio c.t.val)
      (lambda0 s c.toThermalChoice) (4*(247^3 : ℝ)*c.Ct*D ^ (-(1/4) : ℝ)) ≤ c.epsilon ∧
    8*(4*(247^3 : ℝ)*c.Ct*D ^ (-(1/4) : ℝ)) ≤ c.constants.theta ∧
    ∀ α ∈ Icc (s.alpha0/2) (2*s.alpha0), scaleRestrictions s D α c.t.val 60
def prepared (s : Spatial) (c : Choices) : Prop :=
  densityRanges s c ∧ thermalGuarantees s c.toThermalChoice ∧ routeSource c.toRouteChoice

def RouteSelectionStatement : Prop :=
  AreaRoutingStatement → ∃ c : RouteChoice, routeRanges c ∧ routeSource c
def ThermalSelectionStatement (s : Spatial) : Prop :=
  bridgeSpatial s → ContainerJointSupplyStatement s → DeterministicSupplyStatement s →
  Local.SlabInsertionStatement → ∀ rc : RouteChoice, routeRanges rc →
    ∃ c : ThermalChoice, c.toRouteChoice = rc ∧ thermalRanges s c ∧ thermalGuarantees s c
def GroupSelectionStatement : Prop :=
  ∀ (s : Spatial) (c : ThermalChoice), thermalRanges s c →
    ∃ g : GroupChoice, g.toThermalChoice = c ∧ groupRanges s g
def DensitySelectionStatement : Prop :=
  ScaleThresholdStatement → ∀ (s : Spatial) (g : GroupChoice), groupRanges s g →
    ∃ c : Choices, c.toGroupChoice = g ∧ densityRanges s c
def ParameterSelectionStatement (s : Spatial) : Prop :=
  bridgeSpatial s → AreaRoutingStatement → Local.SlabInsertionStatement → ScaleThresholdStatement →
  DeterministicSupplyStatement s → ContainerJointSupplyStatement s → ∃ c : Choices, prepared s c

theorem parameter_selection (s : Spatial) (hRoute : RouteSelectionStatement)
    (hThermal : ThermalSelectionStatement s) (hGroup : GroupSelectionStatement)
    (hDensity : DensitySelectionStatement) : ParameterSelectionStatement s := by
  intro hs hRouting hInsertion hScales hDet hSupply
  obtain ⟨rc, hrc, hsource⟩ := hRoute hRouting
  obtain ⟨tc, htc, htr, htg⟩ := hThermal hs hSupply hDet hInsertion rc hrc
  obtain ⟨gc, hgc, hgr⟩ := hGroup s tc htr
  obtain ⟨c, hc, hdr⟩ := hDensity hScales s gc hgr
  have he : c.toThermalChoice = tc := by
    change c.toGroupChoice.toThermalChoice = tc
    rw [hc,hgc]
  refine ⟨c, hdr, ?_, ?_⟩
  · rw [he]
    exact htg
  · change routeSource c.toThermalChoice.toRouteChoice
    rw [he,htc]
    exact hsource

end SFLean.Full.NCRI
