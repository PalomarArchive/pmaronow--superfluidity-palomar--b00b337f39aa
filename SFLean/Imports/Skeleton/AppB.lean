module

public import SFLean.Statements.Skeleton.Hypotheses

@[expose] public section

noncomputable section
open Real
namespace SFLean.Skeleton

/-- Equation (B.2) (`eq:temp-inc-raw`): raw bound at a threshold chosen from alpha0 alone. -/
def RawIncrementAt (W : World) (α0 Cins Cf D1 : ℝ) : Prop :=
  ∀ (d : Domain), d.Valid → ∀ q : ScaledParams,
    ScaledValid d q → D1 ≤ q.D d → q.α ∈ Set.Icc (α0 / 2) (2 * α0) →
    (match d with
    | .torus => 100 ≤ q.K
    | .box Ω => W.KOmega Ω 64 ≤ q.K) →
    ∀ j : ℕ, 1 ≤ j → j ≤ 2 * q.N → ∀ w : W.Potential, W.potentialGood d w →
      W.freeIncrement d q j w ≤ Cins * q.α + 1 +
        q.T * logPlus (Cf * j / ((q.K : ℝ) ^ 3 * d.unitSize))

/-- Equation (B.2) (`eq:temp-inc-raw`): raw insertion increments for fixed constants. -/
def RawIncrementHolds (W : World) (α0 Cins Cf : ℝ) : Prop :=
  ∃ D1 : ℝ, RawIncrementAt W α0 Cins Cf D1

/-- Equation (B.2) (`eq:temp-inc-raw`): numerical constants precede all spatial choices. -/
def RawIncrementStatement (W : World) : Prop :=
  ∃ Cins ≥ 1, ∃ Cf ≥ 1, ∀ α0 : ℝ,
    (∃ sc : Spatial, SpatialAdmissible W sc ∧ sc.α0 = α0) →
    RawIncrementHolds W α0 Cins Cf

/-- Proposition B.4 (`prop:temp-certificates`): items 4–8 of Section B.1 in binder order.
The standing window includes positive density, temperature and logarithm.
-/
def PropTempCertificatesStatement (W : World) : Prop :=
  ∀ sc : Spatial, SpatialAdmissible W sc → ∀ p1 : ℝ, 0 < p1 →
    ∃ H1 tbar : ℝ, tbar ∈ Set.Ioc 0 1 ∧
      ∀ t ∈ Set.Ioc 0 tbar, ∃ D0 : ℝ, ∀ q : ScaledParams,
        q.t = t → 100 ≤ q.K → D0 ≤ q.D .torus →
        ThermalWindow sc .torus q kappaT →
        (W.slab sc .torus q).JointBound (W.slab sc .torus q).Ppur H1 p1

/-- Proposition B.1(1) (`prop:temp-free-energy`): selected nonempty-configuration conclusion only.
The density threshold depends on alpha0 alone and is uniform in the remaining spatial data.
The form-domain, partition-function and free-energy conclusions are outside this projection. -/
def PropTempNonemptyStatement (W : World) : Prop :=
  ∀ α0 : ℝ, (∃ sc : Spatial, SpatialAdmissible W sc ∧ sc.α0 = α0) →
    ∃ D1 : ℝ, ∀ sc : Spatial, SpatialAdmissible W sc → sc.α0 = α0 → ∀ q : ScaledParams,
    100 ≤ q.K → D1 ≤ q.D .torus → ThermalWindow sc .torus q kappaT →
    ∀ j : ℕ, j ≤ 2 * q.N → W.cfg .torus j q.K (q.r .torus)

end SFLean.Skeleton
