module

public import SFLean.Statements.Skeleton.Scaled
public import SFLean.Imports.Skeleton.Bundle
public import SFLean.Statements.Skeleton.TemperatureOrder

@[expose] public section

noncomputable section
open MeasureTheory Real
namespace SFLean.Skeleton

/-- P1c, Section B.1 (`sec:temp-window`): the complete test-base, time, tilt and density order. -/
def NodeAppendixBOrderStatement (W : World) : Prop :=
  SkeletonImports W → AppendixBOrderStatement W

/-- P1, Section 10.3 Step 1 (`sec:stiff-parameters`): common spatial and numerical constants. -/
def NodeP1Statement (W : World) : Prop := SkeletonImports W → Nonempty (Step1 W)
/-- P2a, Section 10.3 Step 2 (`sec:stiff-parameters`): choose radii before any exponential coefficient. -/
def NodeGeometryStatement (W : World) : Prop :=
  ∀ s : Step1 W, ∃ t : Step2 W, t.toStep1 = s
/-- P2, Section 10.3 Step 3 (`sec:stiff-parameters`): common route coefficients after fixed radii. -/
def NodeP2Statement (W : World) : Prop :=
  SkeletonImports W → ∀ s : Step2 W, ∃ t : Step3 W, t.toStep2 = s
/-- P5, Section 10.3 Step 6 (`sec:stiff-parameters`): the three group size tests. -/
def NodeP5Statement (W : World) : Prop :=
  SkeletonImports W → ∀ s : Step5 W, ∃ t : Step6 W, t.toStep5 = s

/-- P6 consequences, Section 10.3 Step 7 (`sec:stiff-parameters`): every density above the threshold. -/
def GroupBoundsHolds {W : World} (s : Step7 W) : Prop :=
  ∀ D ≥ s.Dmin,
    D ^ (1 / 4 : ℝ) / (4 * Cint * s.M * s.Ct) ≤ (s.m D : ℝ) ∧
    (s.m D : ℝ) ≤ D ^ (1 / 4 : ℝ) / (2 * Cint * s.M * s.Ct) ∧
    1 ≤ s.m D ∧ s.etaGlobal D ≤ 1 / 2 ∧ (s.m D : ℝ) * s.M ≤ s.sc.ℓ * D / 2 ∧
    8 * s.etaLocal D ≤ min (s.εmax / 2) s.rc.theta ∧ s.epsilon D < s.εmax

/-- P7, Section 10.3 Step 8 (`sec:stiff-parameters`): raise only the density threshold. -/
def NodeP7Statement (W : World) : Prop :=
  (∀ s : Step7 W, ∃ t : Step8 W, t.toStep6 = s.toStep6 ∧ s.Dmin ≤ t.Dmin) ∧
  ∀ s : Step9 W, 0 < s.c0 ∧ 0 < s.c1 ∧ 0 < s.toStep6.Csharp ∧
    ∀ Ω : Container, Ω.Valid → 0 < s.c1Container Ω

/-- Q3, Corollary 1.4 (`cor:main-winding-scaling`): covariance lower bound with shared constants. -/
def NodeQ3Statement (W : World) : Prop :=
  SkeletonImports W → ∀ α0 c0 c1 : ℝ, 2 ≤ α0 → 0 < c0 → 0 < c1 →
    EventualStiffnessHolds W α0 c0 c1 → MainStiffnessHolds W α0 c0 c1 →
      WindingScalingLowerHolds W α0 c0 c1

/-- P3a, Section 10.3 Step 4 (`sec:stiff-parameters`): small base arithmetic, ported from Probe 3. -/
def NodeSmallBaseStatement : Prop :=
  ∀ (Rc : ℕ) (ξ p0 Cacc crec cx : ℝ), 0 < ξ → 0 < p0 → 0 ≤ Cacc →
    ∃ pmax : ℝ, Step4Req Rc ξ p0 Cacc crec cx pmax

/-- P6a, Section 10.3 Step 7 (`eq:stiff-groups`): complete floor and cell budget arithmetic. -/
def NodeGroupsArithmeticStatement : Prop :=
  ∀ Ci M Ct ell D : ℝ, 0 < Ci → 0 < M → 0 < Ct → 0 < ell →
    (2 * Ci * M * Ct) ^ 4 ≤ D → 1 / (ell * Ci * Ct) ≤ D ^ (3 / 4 : ℝ) →
    let m : ℝ := mGroups Ci M Ct D
    D ^ (1 / 4 : ℝ) / (4 * Ci * M * Ct) ≤ m ∧
    m ≤ D ^ (1 / 4 : ℝ) / (2 * Ci * M * Ct) ∧ 1 ≤ m ∧
    Ci * m * M * Ct * D ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 ∧ m * M ≤ ell * D / 2

/-- Q1c, Equation (10.8) (`eq:stiff-chi`): complete chi square comparison arithmetic. -/
def NodeChiArithmeticStatement : Prop :=
  ∀ Cs Cx Ci Ct M D m K : ℝ, 0 ≤ Cs → 0 ≤ Cx → 0 < Ci → 0 < Ct → 0 < M →
    0 < D → 0 < K → 1 ≤ m → D ^ (1 / 4 : ℝ) / (4 * Ci * M * Ct) ≤ m →
    Cs / (m * K) + (1 - 1 / m) * (Cx * (4 * Ci * (Ct * D ^ (-(1 / 4 : ℝ))))) / K ≤
      4 * Ci * Ct * (M * Cs + Cx) * D ^ (-(1 / 4 : ℝ)) / K

/-- Q1d, Proposition 10.1 (`prop:stiff-scaled`): full slab count times temperature. -/
def NodeTemperatureCountStatement : Prop :=
  ∀ T δ : ℝ, 0 < T → 0 < δ → δ < 1 / T → 1 / (2 * δ) ≤ T * ⌊(1 / T) / δ⌋₊

/-- P8a, Lemma 11.1 (`lem:ncri-cube`): cube side arithmetic before taking its positive part. -/
def NodeCubeArithmeticStatement : Prop :=
  ∀ (Rin : ℝ) (K : ℕ), 0 < Rin → 20 ≤ Rin * K →
    Rin * K ≤ (Hside Rin K : ℝ) ∧ (Hside Rin K : ℝ) ≤ 2 * Rin * K
/-- Q5a, Corollary 11.8 (`cor:ncri-slab-gain`): the route area margin. -/
def NodeAreaMarginStatement : Prop :=
  ∀ n C : ℝ, 0 ≤ C → 62000 * C ≤ n → n ^ 2 / 500 ≤ n ^ 2 / 250 - 124 * C * n
/-- Q5b, Corollary 11.8 (`cor:ncri-slab-gain`): floor scale and numerical gain constant. -/
def NodeAreaScaleStatement : Prop :=
  ∀ H : ℕ, 128 ≤ H → (H : ℝ) / 128 ≤ (nH H : ℝ) ∧
    ((H : ℝ) / 128) ^ 2 / 1000 = cg * H ^ 2

/-- P1a, Equations (B.3)–(B.5) (`eq:temp-small`, `eq:temp-log`): the Appendix B arithmetic. -/
def NodeThermalArithmeticStatement : Prop :=
  ∀ α0 α Cf Cins D T jV : ℝ, 2 ≤ α0 → α0 / 2 ≤ α → 1 ≤ Cf → 1 ≤ Cins →
    max (2 * Cf) (exp (4 * tau0 α0)) ≤ D → 0 < T → T ≤ tau0 α0 / log D →
    0 < jV → jV ≤ 2 * D →
      T ≤ 1 / 4 ∧ 4 ≤ 1 / T ∧
      T * log (2 * Cf * D) ≤ 2 * tau0 α0 ∧ 2 * tau0 α0 ≤ α / 4 ∧
      Cins * α + 1 + T * logPlus (Cf * jV) ≤ Cinc Cins * α

/-- Compatibility check in Proposition 10.1 (`prop:stiff-scaled`): lambda0 must meet Theorem 7.14.
This is deliberately a separate node; it is not a new field of Step6.
-/
def NodeLambdaCompatibilityStatement (W : World) : Prop :=
  SkeletonImports W → ∀ s : VolumeThreshold W, 1 ≤ s.toStep5.lambda0

/-- Mass compatibility in Corollary 9.12 (`cor:slab-system`): the explicit masses meet Definition 7.2. -/
def NodeMassBoundsStatement : Prop :=
  ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 < zminus t ∧ zminus t ≤ zplus t

/-- V1, citation consistency (`sec:temp-window`): spatial and thermal inputs in a proposed world. -/
def NodeV1Statement (W : World) : Prop :=
  TorusSpatialChoiceStatement W ∧ ContainerSpatialChoiceStatement W ∧
  RawIncrementStatement W ∧ PropTempCertificatesStatement W ∧ PropTempNonemptyStatement W ∧
  PropWallsNonemptyStatement W ∧ WallsRotationThresholdStatement W ∧ LemThermalSlabStatement W ∧
  CertificateMonoStatement W ∧ LemThermalUsefulStatement W ∧ PropThermalContainerStatement W ∧
  CertificateCountBoundsStatement W ∧ TorusActiveNonemptyStatement W ∧ ThermalLawsProbabilityStatement W ∧
  ThermalScalesThresholdStatement W
/-- V2, citation consistency (`sec:surgery`): routes, matching, surgery and their law identifications. -/
def NodeV2Statement (W : World) : Prop :=
  PropVarOneSlabStatement W ∧ LemVarGainStatement W ∧ PropRoutesNominalStatement W ∧
  PropRoutesRouterStatement W ∧ LemRoutesStabilityStatement W ∧ CorRoutesFinalStatement W ∧
  SurgeryConstructionStatement W ∧ ThmSurgeryStatement W ∧ LemSlabInsertionStatement W ∧
  CorSlabSystemStatement W ∧ LemStiffGainStatement W ∧ LCMarkedStatement W ∧ LCStiffGainStatement W
/-- V3, citation consistency (`sec:ncri-proof`): physical and container inputs. -/
def NodeV3Statement (W : World) : Prop :=
  PropIdWindingStatement W ∧ IdWindingCovarianceStatement W ∧ PropIdRotationStatement W ∧
  LCIclStatement W ∧ LCWindingLimitStatement W ∧ LemStiffDilationStatement W ∧
  LemNcriRotationStatement W ∧ LemNcriContainmentStatement W ∧ PropNcriGainStatement W ∧
  LCAreaAverageStatement W ∧ LemNcriDilationStatement W
/-- V4, common choices (`sec:stiff-parameters`): the proposed world's parameter window is inhabited. -/
def NodeV4Statement (W : World) : Prop := Nonempty (VolumeThreshold W)

/-- Q2c, Section 10.4 (`sec:stiff-physical`): the complete return to scaled units. -/
def NodePhysicalRescalingStatement : Prop :=
  ∀
    {α0 κT Dmin δ a L T : ℝ} {N : ℕ}
    (hα0 : 2 ≤ α0) (_hκ : 0 < κT) (hDmin : 1 < Dmin)
    (hτ : κT * α0 / Real.log Dmin ≤ 1 / 4) (hδ : δ ≤ 2)
    (ha : 0 < a) (hL : 0 < L) (hN : 0 < N)
    (hc0 : (N / L ^ 3) * a ^ 3 ≤ 2 * (α0 ^ 3 / (16 * Dmin ^ 2)))
    (hT : 0 < T) (hTs : T ≤ Tstar κT α0 a (N / L ^ 3))
    (hK : 8 ≤ ⌈L / srho α0 a (N / L ^ 3)⌉₊),
    let ρL : ℝ := N / L ^ 3
    let K : ℝ := ⌈L / srho α0 a ρL⌉₊
    let s : ℝ := L / K
    let D : ℝ := N / K ^ 3
    let α : ℝ := ρL * a * s ^ 2
    let TK : ℝ := s ^ 2 * T
    Dmin ≤ D ∧ D ≤ Drho α0 a ρL ∧ α0 / 2 ≤ α ∧ α ≤ α0 ∧ TK * Real.log D ≤ κT * α0 ∧
      δ < 1 / TK

/-- Q2d, Theorem 1.1 (`thm:main-stiffness`): the three eighths power comparison. -/
def NodeFinalPowerStatement : Prop :=
  ∀ {α0 a ρ D Cs δ : ℝ} (hα : 0 < α0) (ha : 0 < a) (hρ : 0 < ρ)
    (hD : 0 < D) (hDle : D ≤ Drho α0 a ρ) (hCs : 0 < Cs) (hδ : 0 < δ),
    1 / (16 * Cs * δ * α0 ^ (9 / 8 : ℝ)) * (ρ * a ^ 3) ^ (3 / 8 : ℝ)
      ≤ D ^ (-(3 / 4) : ℝ) / (16 * Cs * δ)

/-- Q5c, Proposition 11.9 (`prop:ncri-scaled`): slab count and cube side comparison. -/
def NodeAreaVarianceArithmeticStatement : Prop :=
  ∀ {nβ cg H Rin K D β Cs δ : ℝ} (hcg : 0 < cg) (hRin : 0 < Rin) (hK : 0 < K)
    (hD : 0 < D) (hβ : 0 < β) (hCs : 0 < Cs) (hδ : 0 < δ) (hnβ : β / (2 * δ) ≤ nβ)
    (hH : Rin * K ≤ H),
    cg ^ 2 * Rin ^ 5 / (2 * Cs * δ) * D ^ (1 / 4 : ℝ) * β * K ^ 5 ≤
      nβ * cg ^ 2 * H ^ 5 * D ^ (1 / 4 : ℝ) / Cs

/-- P4a, Remark 8.6 (`rem:thermal-order`): purified to ordinary joint bound transfer. -/
def NodeJointLawTransferStatement (W : World) : Prop :=
  LemThermalSlabStatement W → ∀ (sc : Spatial) (d : Domain) (q : ScaledParams),
    d.Valid → ScaledValid d q → 0 < q.α → W.cfg d q.N q.K (q.r d) →
    q.t ∈ Set.Ioc 0 1 → q.δ < q.β →
    ∀ H1 p1 : ℝ, (W.slab sc d q).JointBound (W.slab sc d q).Ppur H1 p1 →
      (W.slab sc d q).JointBound (W.slab sc d q).P H1 p1

/-- P4b, Section 10.3 Step 5 (`sec:stiff-parameters`): increase H1 after a common choice. -/
def NodeJointMonoStatement (W : World) : Prop :=
  CertificateMonoStatement W → ∀ (sc : Spatial) (d : Domain) (q : ScaledParams)
    (H1 H2 p1 : ℝ) (P : Measure (W.slab sc d q).Sample), H1 ≤ H2 →
      (W.slab sc d q).JointBound P H1 p1 → (W.slab sc d q).JointBound P H2 p1

/-- Q1e, Definition 7.5 (`def:surgery-move`): full measure attained set implies the correct qualifier. -/
def NodeQualifierStatement : Prop :=
  ∀ (S : SlabModel) (P : S.Exp → Prop) (E0 : Set S.Exp),
    S.ν E0ᶜ = 0 → E0 ⊆ Set.range S.exposed → S.ForAttainedE P → S.ForNuAeE P

/-- Q2e, Theorem 1.1 (`thm:main-stiffness`): real lower limit with an explicit upper bound. -/
def NodeLiminfComparisonStatement : Prop :=
  ∀ (u g : ℕ → ℝ) (c bound : ℝ), Filter.Tendsto g Filter.atTop (nhds c) →
    (∀ᶠ k in Filter.atTop, g k ≤ u k) → (∀ᶠ k in Filter.atTop, u k ≤ bound) →
      LiminfGe u c ∧ c ≤ Filter.liminf u Filter.atTop

/-- P1b, Proposition 8.5 (`prop:thermal-certificates`): deduce the numerical thermal conclusion. -/
def NodeThermalCertificatesStatement (W : World) : Prop :=
  PropTempCertificatesStatement W → PropThermalCertificatesStatement W

/-- Q7, Remark 1.10 (`rem:intro-units`): algebraic projection of the physical unit coefficients only. -/
def NodePhysicalUnitsStatement : Prop := PhysicalUnitsStatement

/-- Q1a, Proposition 10.1 (`prop:stiff-scaled`): discharge Corollary 9.12 and Theorem 7.14. -/
def NodeQ1aStatement (W : World) : Prop :=
  SkeletonImports W → NodeMassBoundsStatement → NodeLambdaCompatibilityStatement W → NodeChiArithmeticStatement →
  (∀ s : Step7 W, GroupBoundsHolds s) →
  ∀ (s : VolumeThreshold W) (q : ScaledParams), ScaledInput W s .torus q →
    s.K0 ≤ q.K → SurgeryEstimates W s .torus q ∧ MarkedSurgeryEstimates W s .torus q

/-- Q1b, Proposition 10.1 (`prop:stiff-scaled`): winding gain, variance amplification, and identity. -/
def NodeQ1bStatement (W : World) : Prop :=
  NodeTemperatureCountStatement →
  SkeletonImports W → NodeQ1aStatement W → NodeMassBoundsStatement → NodeLambdaCompatibilityStatement W →
  NodeChiArithmeticStatement →
  (∀ s : Step7 W, GroupBoundsHolds s) →
    PropStiffScaledStatement W

/-- Q4, Equation (11.4) (`eq:ncri-chi`): surgery at scale H, with active route containment. -/
def NodeQ4Statement (W : World) : Prop :=
  SkeletonImports W → NodeMassBoundsStatement → NodeLambdaCompatibilityStatement W → NodeChiArithmeticStatement →
  (∀ s : Step7 W, GroupBoundsHolds s) → EqNcriChiStatement W
/-- Q6c, Section 11.6 (`sec:ncri-proof`): rescaling with positive real effective count N/size(Omega). -/
def NodeContainerRescalingStatement : Prop :=
  ∀
    {α0 κT Dmin δ a L T : ℝ} {N : ℝ}
    (hα0 : 2 ≤ α0) (_hκ : 0 < κT) (hDmin : 1 < Dmin)
    (hτ : κT * α0 / Real.log Dmin ≤ 1 / 4) (hδ : δ ≤ 2)
    (ha : 0 < a) (hL : 0 < L) (hN : 0 < N)
    (hc0 : (N / L ^ 3) * a ^ 3 ≤ 2 * (α0 ^ 3 / (16 * Dmin ^ 2)))
    (hT : 0 < T) (hTs : T ≤ Tstar κT α0 a (N / L ^ 3))
    (hK : 8 ≤ ⌈L / srho α0 a (N / L ^ 3)⌉₊),
    let ρL : ℝ := N / L ^ 3
    let K : ℝ := ⌈L / srho α0 a ρL⌉₊
    let s : ℝ := L / K
    let D : ℝ := N / K ^ 3
    let α : ℝ := ρL * a * s ^ 2
    let TK : ℝ := s ^ 2 * T
    Dmin ≤ D ∧ D ≤ Drho α0 a ρL ∧ α0 / 2 ≤ α ∧ α ≤ α0 ∧ TK * Real.log D ≤ κT * α0 ∧
      δ < 1 / TK

/-- P3, Section 10.3 Step 4 (`sec:stiff-parameters`): environment bases after all coefficients. -/
def NodeP3Statement (W : World) : Prop :=
  NodeSmallBaseStatement → SkeletonImports W → ∀ s : Step3 W, ∃ t : Step4 W, t.toStep3 = s
/-- P4, Section 10.3 Step 5 (`sec:stiff-parameters`): common H1, then time, thresholds and Ct. -/
def NodeP4Statement (W : World) : Prop :=
  NodeJointLawTransferStatement W → NodeJointMonoStatement W →
  SkeletonImports W → ∀ s : Step4 W, ∃ t : Step5 W, t.toStep4 = s
/-- P6, Section 10.3 Step 7 (`sec:stiff-parameters`): existence and all printed consequences. -/
def NodeP6Statement (W : World) : Prop :=
  (SkeletonImports W → ∀ s : Step6 W, ∃ t : Step7 W, t.toStep6 = s) ∧
  (NodeGroupsArithmeticStatement → ∀ s : Step7 W, GroupBoundsHolds s)

/-- P8, volume thresholds (`sec:stiff-parameters`, `sec:ncri-parameters`): both geometries. -/
def NodeP8Statement (W : World) : Prop :=
  (SkeletonImports W → ∀ s : Step9 W, ∃ t : VolumeThreshold W, t.toStep9 = s) ∧
  (NodeCubeArithmeticStatement → SkeletonImports W → ∀ (s : VolumeThreshold W) (Ω : Container), Ω.Valid →
    Nonempty (ContainerThreshold W s Ω))

/-- P9, Section 10.3 (`sec:stiff-parameters`): chain the extension nodes in the printed order. -/
def NodeP9Statement (W : World) : Prop :=
  NodeSmallBaseStatement → NodeJointLawTransferStatement W → NodeJointMonoStatement W →
  NodeP1Statement W → NodeGeometryStatement W → NodeP2Statement W → NodeP3Statement W → NodeP4Statement W →
  NodeP5Statement W → NodeP6Statement W → NodeP7Statement W → NodeP8Statement W →
  SkeletonImports W → OrderOfChoicesStatement W

/-- Q2a, Theorem 1.1 proof and Remark 1.7 (`sec:stiff-physical`): finite size change of units. -/
def NodeQ2aStatement (W : World) : Prop :=
  NodePhysicalRescalingStatement → NodeFinalPowerStatement →
  SkeletonImports W → PropStiffScaledStatement W → ∀ s : VolumeThreshold W,
    UniformStiffnessHolds W s.sc.α0 s.toStep9.c0 s.toStep9.c1
/-- Q2b, Theorem 1.1 (`thm:main-stiffness`): the eventual and real lower limits. -/
def NodeQ2bStatement (W : World) : Prop :=
  NodeLiminfComparisonStatement →
  SkeletonImports W → ∀ α0 c0 c1 : ℝ, 2 ≤ α0 → 0 < c0 → 0 < c1 →
    UniformStiffnessHolds W α0 c0 c1 →
      EventualStiffnessHolds W α0 c0 c1 ∧ MainStiffnessHolds W α0 c0 c1
/-- Q5, Corollary 11.8 and Proposition 11.9 (`cor:ncri-slab-gain`, `prop:ncri-scaled`). -/
def NodeQ5Statement (W : World) : Prop :=
  NodeAreaMarginStatement → NodeAreaScaleStatement → NodeAreaVarianceArithmeticStatement →
  NodeTemperatureCountStatement →
  SkeletonImports W → (∀ s : Step7 W, GroupBoundsHolds s) → EqNcriChiStatement W →
    CorNcriSlabGainStatement W ∧ PropNcriScaledStatement W
/-- Q6a, Theorem 1.2 proof (`sec:ncri-proof`): physical units, least variance and inertia fraction. -/
def NodeQ6aStatement (W : World) : Prop :=
  NodeContainerRescalingStatement → NodeFinalPowerStatement →
  SkeletonImports W → PropNcriScaledStatement W →
  (∀ (s : VolumeThreshold W) (Ω : Container), Ω.Valid → Nonempty (ContainerThreshold W s Ω)) →
    ∀ (s : VolumeThreshold W) (Ω : Container), Ω.Valid →
      UniformNcriHolds W s.sc.α0 Ω s.toStep9.c0 (s.toStep9.c1Container Ω)
/-- Q6b, Theorem 1.2 (`thm:main-ncri`): both limits after the uniform finite size bound. -/
def NodeQ6bStatement (W : World) : Prop :=
  NodeLiminfComparisonStatement →
  SkeletonImports W → ∀ (α0 c0 c1 : ℝ) (Ω : Container), Ω.Valid →
    2 ≤ α0 → 0 < c0 → 0 < c1 → UniformNcriHolds W α0 Ω c0 c1 →
      EventualNcriHolds W α0 Ω c0 c1 ∧ MainNcriHolds W α0 Ω c0 c1

/-- V2a, Chapter 6 citations (`prop:routes-nominal`, `prop:routes-router`): toy route laws. -/
def NodeToyRoutesStatement (W : World) : Prop :=
  PropRoutesNominalStatement W ∧ PropRoutesRouterStatement W ∧
  LemRoutesStabilityStatement W ∧ CorRoutesFinalStatement W

/-- V2b, Chapters 7 and 9 (`def:surgery-move`, `cor:slab-system`): toy matching and insertion data. -/
def NodeToyMatchingStatement (W : World) : Prop :=
  SurgeryConstructionStatement W ∧ LemSlabInsertionStatement W ∧
  CorSlabSystemStatement W ∧ LemStiffGainStatement W

/-- V2c, Chapters 5 and 7 (`prop:var-one-slab`, `thm:surgery`): toy variance and surgery bounds. -/
def NodeToyVarianceStatement (W : World) : Prop :=
  PropVarOneSlabStatement W ∧ LemVarGainStatement W ∧ ThmSurgeryStatement W ∧
  LCMarkedStatement W ∧ LCStiffGainStatement W

end SFLean.Skeleton
