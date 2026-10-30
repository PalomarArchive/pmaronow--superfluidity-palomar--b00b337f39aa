module

public import SFLean.Imports.Skeleton.AppB
public import SFLean.Imports.Skeleton.Ch06
public import SFLean.Imports.Skeleton.Ch08
public import SFLean.Imports.Skeleton.Ch09

@[expose] public section

noncomputable section
open Real
namespace SFLean.Skeleton

/-- Section 10.3 Step 1 and B.1 items 1–3,9 (`sec:stiff-parameters`, `sec:temp-window`). -/
structure Step1 (W : World) where
  /-- The five spatial constants, fixed in their displayed order. -/
  sc : Spatial
  /-- Common temperature free admissibility for both geometries. -/
  spatial : SpatialAdmissible W sc
  /-- The numerical raw insertion constants. -/
  Cins : ℝ
  /-- Section 10.3 (`sec:stiff-parameters`): the recorded Cf datum or requirement, with its displayed dependencies. -/
  Cf : ℝ
  /-- Section 10.3 (`sec:stiff-parameters`): the recorded Cins_ge datum or requirement, with its displayed dependencies. -/
  Cins_ge : 1 ≤ Cins
  /-- Section 10.3 (`sec:stiff-parameters`): the recorded Cf_ge datum or requirement, with its displayed dependencies. -/
  Cf_ge : 1 ≤ Cf
  /-- Section 10.3 (`sec:stiff-parameters`): the recorded raw datum or requirement, with its displayed dependencies. -/
  raw : RawIncrementHolds W sc.α0 Cins Cf
  /-- The threshold K1 is the numerical value from Appendix B. -/
  certificates : ThermalCertificatesHolds W sc kappaT 100

/-- Equation (B.1) (`eq:temp-window`): fixed before the base p1. -/
def Step1.tau {W : World} (s : Step1 W) : ℝ := tau0 s.sc.α0
/-- Equation (B.5) (`eq:temp-constants`): numerical insertion coefficient. -/
def Step1.insertion {W : World} (s : Step1 W) : ℝ := Cinc s.Cins
/-- Equation (B.5) (`eq:temp-constants`): color gap base. -/
def Step1.m0 {W : World} (s : Step1 W) : ℝ := colorBase s.Cins s.sc.α0

/-- Section 10.3 Step 2 and Section 11.5 Step 2 (`sec:stiff-parameters`, `sec:ncri-parameters`). -/
structure Step2 (W : World) extends Step1 W where
  /-- Encounter and component radii, with shell and perturbation radius one. -/
  R : ℕ
  /-- Section 10.3 (`sec:stiff-parameters`): the recorded Rc datum or requirement, with its displayed dependencies. -/
  Rc : ℕ
  /-- Section 10.3 (`sec:stiff-parameters`): the recorded R_ge datum or requirement, with its displayed dependencies. -/
  R_ge : 123 ≤ R
  /-- Section 10.3 (`sec:stiff-parameters`): the recorded Rc_ge datum or requirement, with its displayed dependencies. -/
  Rc_ge : R + 2 ≤ Rc

/-- Section 10.3 Step 3 (`sec:stiff-parameters`): common exponential coefficients. -/
structure Step3 (W : World) extends Step2 W where
  /-- The coefficients are chosen before the environment bases. -/
  coeff : RouteCoefficients
  /-- Section 10.3 Step 3 (`sec:stiff-parameters`): the recorded R_eq datum or requirement, with its displayed dependencies. -/
  R_eq : coeff.R = R
  /-- Section 10.3 Step 3 (`sec:stiff-parameters`): the recorded Rc_eq datum or requirement, with its displayed dependencies. -/
  Rc_eq : coeff.Rc = Rc
  /-- Section 10.3 Step 3 (`sec:stiff-parameters`): the recorded kappa_mem datum or requirement, with its displayed dependencies. -/
  kappa_mem : coeff.κ ∈ Set.Ioc 0 1
  /-- Section 10.3 Step 3 (`sec:stiff-parameters`): the recorded xi_mem datum or requirement, with its displayed dependencies. -/
  xi_mem : coeff.ξ ∈ Set.Ioc 0 1
  /-- Section 10.3 Step 3 (`sec:stiff-parameters`): the recorded Cch_eq datum or requirement, with its displayed dependencies. -/
  Cch_eq : coeff.Cch = 54 * (2 * (R : ℝ) + 1) ^ 3
  /-- Section 10.3 Step 3 (`sec:stiff-parameters`): the recorded p0_eq datum or requirement, with its displayed dependencies. -/
  p0_eq : coeff.p0 = 1 / 1458
  /-- Section 10.3 Step 3 (`sec:stiff-parameters`): the recorded Cacc_nonneg datum or requirement, with its displayed dependencies. -/
  Cacc_nonneg : 0 ≤ coeff.Cacc
  /-- Section 10.3 Step 3 (`sec:stiff-parameters`): the recorded nominal datum or requirement, with its displayed dependencies. -/
  nominal : NominalHolds W R Rc coeff.κ coeff.ξ coeff.Ch
  /-- Section 10.3 Step 3 (`sec:stiff-parameters`): the recorded router datum or requirement, with its displayed dependencies. -/
  router : RouterHolds W coeff.Cacc
  /-- The final coefficient is the shared nominal excess coefficient. -/
  Cfin_eq : ∀ c : ℝ, coeff.Cfin c = coeff.Ch
  /-- Section 10.3 Step 3 (`sec:stiff-parameters`): the recorded Ch_pos datum or requirement, with its displayed dependencies. -/
  Ch_pos : 0 < coeff.Ch
  /-- Section 10.3 Step 3 (`sec:stiff-parameters`): the recorded Cs_eq datum or requirement, with its displayed dependencies. -/
  Cs_eq : coeff.Cs = coeff.Ch
  /-- Epsilon is fixed first, then the strict reconstruction margin. -/
  εmax : ℝ
  /-- Section 10.3 Step 3 (`sec:stiff-parameters`): the recorded εmax_pos datum or requirement, with its displayed dependencies. -/
  εmax_pos : 0 < εmax
  /-- Section 10.3 Step 3 (`sec:stiff-parameters`): the recorded εmax_le datum or requirement, with its displayed dependencies. -/
  εmax_le : εmax ≤ coeff.κ / 4
  /-- Section 10.3 Step 3 (`sec:stiff-parameters`): the recorded crec datum or requirement, with its displayed dependencies. -/
  crec : ℝ
  /-- Section 10.3 Step 3 (`sec:stiff-parameters`): the recorded crec_gt datum or requirement, with its displayed dependencies. -/
  crec_gt : log 4 + coeff.Cch * εmax + 1 < crec

/-- Section 10.3 Step 4 (`sec:stiff-parameters`): requirements before the thermal choices. -/
structure Step4Req (Rc : ℕ) (ξ p0 Cacc crec cx pmax : ℝ) : Prop where
  /-- Section 10.3 Step 4 (`sec:stiff-parameters`): the recorded pos datum or requirement, with its displayed dependencies. -/
  pos : 0 < pmax
  /-- Section 10.3 Step 4 (`sec:stiff-parameters`): the recorded lt_one datum or requirement, with its displayed dependencies. -/
  lt_one : pmax < 1
  /-- Section 10.3 Step 4 (`sec:stiff-parameters`): the recorded small datum or requirement, with its displayed dependencies. -/
  small : ∀ p : ℝ, 0 < p → p ≤ pmax →
    p ≤ p0 ∧ Cacc * p ≤ 1 / 2 ∧
      (2 * Rc + 1) ^ 6 * p * exp (2 * crec) ≤ exp (-2) ∧ 2 * zeta Rc p (2 * crec) ≤ ξ
  /-- Section 10.3 Step 4 (`sec:stiff-parameters`): the recorded cross datum or requirement, with its displayed dependencies. -/
  cross : (2 * Rc + 1) ^ 6 * (2 * pmax) * exp cx ≤ exp (-2) ∧
    2 * zeta Rc (2 * pmax) cx ≤ ξ

/-- Section 10.3 Step 4 (`sec:stiff-parameters`): small base, then prescribed base p1. -/
structure Step4 (W : World) extends Step3 W where
  /-- Section 10.3 Step 4 (`sec:stiff-parameters`): the recorded pmax datum or requirement, with its displayed dependencies. -/
  pmax : ℝ
  /-- Section 10.3 Step 4 (`sec:stiff-parameters`): the recorded base datum or requirement, with its displayed dependencies. -/
  base : Step4Req Rc coeff.ξ coeff.p0 coeff.Cacc crec coeff.crossExponent pmax
  /-- The environment function is chosen at this step, without changing coefficients. -/
  rc : RouteConstants
  /-- Section 10.3 Step 4 (`sec:stiff-parameters`): the recorded coefficients_eq datum or requirement, with its displayed dependencies. -/
  coefficients_eq : rc.toRouteCoefficients = coeff
  /-- Section 10.3 Step 4 (`sec:stiff-parameters`): the recorded penv_spec datum or requirement, with its displayed dependencies. -/
  penv_spec : ∀ c ≥ 0, 0 < rc.penv c ∧
    (2 * (Rc : ℝ) + 1) ^ 6 * rc.penv c * exp c ≤ exp (-2) ∧
    2 * zeta Rc (rc.penv c) c ≤ coeff.ξ
  /-- Section 10.3 Step 4 (`sec:stiff-parameters`): the recorded reconstruction_base datum or requirement, with its displayed dependencies. -/
  reconstruction_base : rc.penv (2 * crec) = pmax
  /-- Section 10.3 Step 4 (`sec:stiff-parameters`): the recorded cross_base datum or requirement, with its displayed dependencies. -/
  cross_base : rc.penv rc.crossExponent = 2 * pmax
  /-- Section 10.3 Step 4 (`sec:stiff-parameters`): the recorded p1 datum or requirement, with its displayed dependencies. -/
  p1 : ℝ
  /-- Section 10.3 Step 4 (`sec:stiff-parameters`): the recorded p1_mem datum or requirement, with its displayed dependencies. -/
  p1_mem : p1 ∈ Set.Ioo 0 (pmax / 2)

/-- Section 10.3 Step 5 (`sec:stiff-parameters`): one chosen common H1 and time,
then the common density thresholds and insertion constant. This fixed-time
record is a projection of the fully quantified AppendixBOrderStatement; it
does not claim a successive-choice theorem for all smaller times by itself. -/
structure Step5 (W : World) extends Step4 W where
  /-- Section 10.3 Step 5 (`sec:stiff-parameters`): the recorded H1 datum or requirement, with its displayed dependencies. -/
  H1 : ℝ
  /-- Section 10.3 Step 5 (`sec:stiff-parameters`): the recorded H1_pos datum or requirement, with its displayed dependencies. -/
  H1_pos : 0 < H1
  /-- Section 10.3 Step 5 (`sec:stiff-parameters`): the recorded tbar datum or requirement, with its displayed dependencies. -/
  tbar : ℝ
  /-- Section 10.3 Step 5 (`sec:stiff-parameters`): the recorded tbar_mem datum or requirement, with its displayed dependencies. -/
  tbar_mem : tbar ∈ Set.Ioc 0 1
  /-- Section 10.3 Step 5 (`sec:stiff-parameters`): the recorded t datum or requirement, with its displayed dependencies. -/
  t : ℝ
  /-- Section 10.3 Step 5 (`sec:stiff-parameters`): the recorded t_mem datum or requirement, with its displayed dependencies. -/
  t_mem : t ∈ Set.Ioc 0 tbar
  /-- Section 10.3 Step 5 (`sec:stiff-parameters`): the recorded D0 datum or requirement, with its displayed dependencies. -/
  D0 : ℝ
  /-- The Appendix B density requirements included in the common threshold. -/
  D0_floor : max (2 * Cf) (exp (4 * toStep1.tau)) ≤ D0
  /-- The nonempty domain thresholds of B.1(1) and A.9(1) are included. -/
  nonempty : ∀ (d : Domain) (q : ScaledParams), d.Valid →
    (match d with
    | .torus => 100 ≤ q.K
    | .box Ω => W.KOmega Ω 64 ≤ q.K) →
    D0 ≤ q.D d → ThermalWindow sc d q kappaT → W.cfg d q.N q.K (q.r d)
  /-- The common ordinary slab joint bound after the law transfer. -/
  thermal : ∀ (d : Domain) (q : ScaledParams), d.Valid → q.t = t →
    (match d with
    | .torus => 100 ≤ q.K
    | .box Ω => W.KOmega Ω 64 ≤ q.K) →
    D0 ≤ q.D d → ThermalWindow sc d q kappaT →
    (W.slab sc d q).JointBound (W.slab sc d q).P H1 p1
  /-- Section 10.3 Step 5 (`sec:stiff-parameters`): the recorded useful datum or requirement, with its displayed dependencies. -/
  useful : ∀ (d : Domain) (q : ScaledParams), UsefulSetting sc d q →
    q.t = t → D0 ≤ q.D d → (W.slab sc d q).usefulLabels H1 t
  /-- A positive enlargement of the finite constant of Lemma 9.9. -/
  Ct : ℝ
  /-- Section 10.3 Step 5 (`sec:stiff-parameters`): the recorded Ct_pos datum or requirement, with its displayed dependencies. -/
  Ct_pos : 0 < Ct
  /-- Section 10.3 Step 5 (`sec:stiff-parameters`): the recorded Ct_spec datum or requirement, with its displayed dependencies. -/
  Ct_spec : LemSlabInsertionHolds W sc t Ct

/-- Section 10.3 Step 5 (`sec:stiff-parameters`): full slab duration. -/
def Step5.delta {W : World} (s : Step5 W) : ℝ := 2 * s.t
/-- Section 10.3 Step 5 (`sec:stiff-parameters`): useful label fraction. -/
def Step5.qu {W : World} (s : Step5 W) : ℝ := SFLean.Skeleton.qu s.sc.ℓ s.H1
/-- Section 10.3 Step 6 (`sec:stiff-parameters`): the printed lambda0, without an added lower bound. -/
def Step5.lambda0 {W : World} (s : Step5 W) : ℝ := 8 / s.qu

/-- Section 10.3 Step 6 (`sec:stiff-parameters`): group size with the three printed tests. -/
structure Step6 (W : World) extends Step5 W where
  /-- Section 10.3 Step 6 (`sec:stiff-parameters`): the recorded M datum or requirement, with its displayed dependencies. -/
  M : ℕ
  /-- Section 10.3 Step 6 (`sec:stiff-parameters`): the recorded quM datum or requirement, with its displayed dependencies. -/
  quM : 16 ≤ toStep5.qu * M
  /-- Section 10.3 Step 6 (`sec:stiff-parameters`): the recorded tail datum or requirement, with its displayed dependencies. -/
  tail : exp (-(toStep5.qu * M / 8)) < pmax / 2
  /-- Section 10.3 Step 6 (`sec:stiff-parameters`): the recorded group_error datum or requirement, with its displayed dependencies. -/
  group_error : C1 (massRatio t) toStep5.lambda0 / mstar toStep5.qu M < εmax / 2

/-- Proposition 9.11 (`prop:slab-vulnerable`): group accessibility threshold. -/
def Step6.mst {W : World} (s : Step6 W) : ℕ := mstar s.toStep5.qu s.M
/-- Section 10.3 Step 6 (`sec:stiff-parameters`): single group base. -/
def Step6.p {W : World} (s : Step6 W) : ℝ := s.p1 + exp (-(s.toStep5.qu * s.M / 8))
/-- Section 10.3 Step 6 (`sec:stiff-parameters`): two group base. -/
def Step6.px {W : World} (s : Step6 W) : ℝ := s.p1 + 2 * exp (-(s.toStep5.qu * s.M / 8))
/-- Theorem 7.14 (`thm:surgery`): same group coefficient, fixed before density choices. -/
def Step6.Cstar {W : World} (s : Step6 W) : ℝ := s.rc.Cstar s.εmax s.crec
/-- Section 10.3 Step 8 (`sec:stiff-parameters`): comparison constant depends only on Steps 1–6. -/
def Step6.Csharp {W : World} (s : Step6 W) : ℝ :=
  4 * Cint * s.Ct * (s.M * s.Cstar + s.rc.Ccross)

end SFLean.Skeleton
