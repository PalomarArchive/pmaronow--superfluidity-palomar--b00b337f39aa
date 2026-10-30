module

public import SFLean.Statements.Skeleton.ChoicesEarly

@[expose] public section

noncomputable section
open Real
namespace SFLean.Skeleton

/-- Section 10.3 Step 7 (`sec:stiff-parameters`): density threshold, with both geometries. -/
structure Step7 (W : World) extends Step6 W where
  /-- Section 10.3 Step 7 (`sec:stiff-parameters`): the recorded D1 datum or requirement, with its displayed dependencies. -/
  D1 : ℝ
  /-- Section 10.3 Step 7 (`sec:stiff-parameters`): the recorded D1_spec datum or requirement, with its displayed dependencies. -/
  D1_spec : CorSlabSystemThreshold W sc t D0 M D1
  /-- Section 10.3 Step 7 (`sec:stiff-parameters`): the recorded Dmin datum or requirement, with its displayed dependencies. -/
  Dmin : ℝ
  /-- Section 10.3 Step 7 (`sec:stiff-parameters`): the recorded Dmin_ge datum or requirement, with its displayed dependencies. -/
  Dmin_ge : D1 ≤ Dmin
  /-- Section 10.3 Step 7 (`sec:stiff-parameters`): the recorded Dmin_gt datum or requirement, with its displayed dependencies. -/
  Dmin_gt : 2 < Dmin
  /-- Section 10.3 Step 7 (`sec:stiff-parameters`): the recorded groups datum or requirement, with its displayed dependencies. -/
  groups : (2 * Cint * M * Ct) ^ 4 ≤ Dmin
  /-- Section 10.3 Step 7 (`sec:stiff-parameters`): the recorded local_error datum or requirement, with its displayed dependencies. -/
  local_error : 32 * Cint * Ct * Dmin ^ (-(1 / 4 : ℝ)) ≤ min (εmax / 2) rc.theta
  /-- Section 10.3 Step 7 (`sec:stiff-parameters`): the recorded cell_budget datum or requirement, with its displayed dependencies. -/
  cell_budget : 1 / (sc.ℓ * Cint * Ct) ≤ Dmin ^ (3 / 4 : ℝ)
  /-- Section 10.3 Step 7 (`sec:stiff-parameters`): the recorded temperature datum or requirement, with its displayed dependencies. -/
  temperature : toStep1.tau / log Dmin ≤ 1 / 4
  /-- The standing local scale conditions covered by the Corollary 9.12 threshold. -/
  scales : ∀ (d : Domain) (q : ScaledParams), d.Valid → ScaledValid d q →
    q.t = t → Dmin ≤ q.D d → q.α ∈ Set.Icc (sc.α0 / 2) (2 * sc.α0) →
      (W.slab sc d q).scales

/-- Equation (10.7) (`eq:stiff-groups`): group count for every density above the threshold. -/
def Step7.m {W : World} (s : Step7 W) (D : ℝ) : ℕ := mGroups Cint s.M s.Ct D
/-- Lemma 9.9 (`lem:slab-insertion`): global collision error. -/
def Step7.etaGlobal {W : World} (s : Step7 W) (D : ℝ) : ℝ :=
  Cint * s.m D * s.M * s.Ct * D ^ (-(1 / 4 : ℝ))
/-- Lemma 9.9 (`lem:slab-insertion`): one opponent error. -/
def Step7.etaOne {W : World} (s : Step7 W) (D : ℝ) : ℝ := s.Ct * D ^ (-(1 / 4 : ℝ))
/-- Definition 7.2 (`def:surgery-hypotheses`): local error, independent of the group count. -/
def Step7.etaLocal {W : World} (s : Step7 W) (D : ℝ) : ℝ := 4 * Cint * s.etaOne D
/-- Equation (7.17) (`eq:surgery-eps`): the total exponent for the chosen group size. -/
def Step7.epsilon {W : World} (s : Step7 W) (D : ℝ) : ℝ :=
  C1 (massRatio s.t) s.toStep5.lambda0 / s.toStep6.mst + 8 * s.etaLocal D

/-- Section 10.3 Step 8 (`sec:stiff-parameters`): final density increase.
Csharp remains a function of Step6; increasing Dmin cannot change it.
-/
structure Step8 (W : World) extends Step7 W where
  /-- Section 10.3 Step 8 (`sec:stiff-parameters`): the recorded comparison datum or requirement, with its displayed dependencies. -/
  comparison : 1 ≤ 8 * toStep6.Csharp * toStep5.delta * Dmin ^ (3 / 4 : ℝ)

/-- Section 10.3 Step 9 (`sec:stiff-parameters`): physical variables are subsequently bound.
No physical parameter or region is a field of this record.
-/
structure Step9 (W : World) extends Step8 W where

/-- Section 10.4 (`sec:stiff-physical`): the shared dilute threshold. -/
def Step9.c0 {W : World} (s : Step9 W) : ℝ := s.sc.α0 ^ 3 / (16 * s.Dmin ^ 2)
/-- Section 10.4 (`sec:stiff-physical`): the torus lower bound coefficient. -/
def Step9.c1 {W : World} (s : Step9 W) : ℝ :=
  1 / (16 * s.toStep6.Csharp * s.toStep5.delta * s.sc.α0 ^ (9 / 8 : ℝ))
/-- Equation (11.18) (`eq:ncri-cOmega`): container comparison coefficient. -/
def Step9.cOmega {W : World} (s : Step9 W) (Ω : Container) : ℝ :=
  SFLean.Skeleton.cOmega Ω.Rin s.toStep6.Csharp s.toStep5.delta
/-- Theorem 1.2 proof (`thm:main-ncri`): coefficient depends on Omega only through R_in. -/
def Step9.c1Container {W : World} (s : Step9 W) (Ω : Container) : ℝ :=
  s.cOmega Ω / s.sc.α0 ^ (9 / 8 : ℝ)

/-- Section 10.3, last paragraph (`sec:stiff-parameters`): any threshold with the printed properties.
Reading: minimality is unnecessary for every subsequent assertion.
-/
structure VolumeThreshold (W : World) extends Step9 W where
  /-- Section 10.3, last paragraph (`sec:stiff-parameters`): the recorded K0 datum or requirement, with its displayed dependencies. -/
  K0 : ℕ
  /-- Section 10.3, last paragraph (`sec:stiff-parameters`): the recorded K0_ge datum or requirement, with its displayed dependencies. -/
  K0_ge : 2000 ≤ K0
  /-- Section 10.3, last paragraph (`sec:stiff-parameters`): the recorded lattice datum or requirement, with its displayed dependencies. -/
  lattice : rc.K0 ≤ K0

/-- Section 11.5 (K1)–(K3) (`sec:ncri-parameters`): a rotation independent threshold.
Reading: any sufficient threshold is recorded; its printed leastness is not used
by a subsequent inequality or conclusion. -/
structure ContainerThreshold (W : World) (s : VolumeThreshold W) (Ω : Container) where
  /-- Section 11.5 (K1)–(K3) (`sec:ncri-parameters`): the recorded K0 datum or requirement, with its displayed dependencies. -/
  K0 : ℕ
  /-- Section 11.5 (K1)–(K3) (`sec:ncri-parameters`): the recorded base_ge datum or requirement, with its displayed dependencies. -/
  base_ge : s.K0 ≤ K0
  /-- K1: depth, inner cube, and area margin. -/
  K1 : ∀ K ≥ K0, 64 ≤ Ω.Rin * K ∧ 2 ^ 14 ≤ Hnat Ω.Rin K ∧
    max 256 (62000 * Cerr s.t) ≤ (nH (Hnat Ω.Rin K) : ℝ)
  /-- K2 is uniform over every rotation. -/
  K2 : ∀ Θ : Rotation, IsRotation Θ → W.KOmega (W.rotate Θ Ω) 64 ≤ K0
  /-- K3: nominal, acceptance and surgery scale threshold. -/
  K3 : ∀ K ≥ K0, s.rc.K0 ≤ Hnat Ω.Rin K

/-- Proposition 10.1 (`prop:stiff-scaled`): scaled inputs for a fixed admissible choice. -/
def ScaledInput (W : World) (s : VolumeThreshold W) (d : Domain) (q : ScaledParams) : Prop :=
  d.Valid ∧ ScaledValid d q ∧ W.cfg d q.N q.K (q.r d) ∧
  q.t = s.t ∧ q.M = s.M ∧ q.m = s.toStep7.m (q.D d) ∧
  s.Dmin ≤ q.D d ∧ q.α ∈ Set.Icc (s.sc.α0 / 2) (2 * s.sc.α0) ∧ q.δ < q.β ∧
  (W.slab s.sc d q).JointBound (W.slab s.sc d q).P s.H1 s.p1

/-- Section 10.3 (`sec:stiff-parameters`): existence of all common choices and lattice thresholds. -/
def OrderOfChoicesStatement (W : World) : Prop := Nonempty (VolumeThreshold W)

end SFLean.Skeleton
