module

public import SFLean.Imports.Skeleton.Ch10

@[expose] public section

noncomputable section
open MeasureTheory
namespace SFLean.Skeleton

/-- Lemma 11.3 and its following paragraph (`lem:ncri-rotation`): actual rotated
carrier, chosen ball, configuration equivalence, and scalar directional covariance.
The path-law pushforward and full tensor identity are omitted from this selected consequence. -/
def LemNcriRotationStatement (W : World) : Prop :=
  ∀ Ω : Container, Ω.Valid → ∀ Θ : Rotation, IsRotation Θ →
    (W.rotate Θ Ω).Valid ∧ (W.rotate Θ Ω).size = Ω.size ∧
    (W.rotate Θ Ω).Rin = Ω.Rin ∧
    (W.rotate Θ Ω).carrier = Θ '' Ω.carrier ∧ (W.rotate Θ Ω).center = Θ Ω.center ∧
    (∀ (N : ℕ) (L a : ℝ), 0 < L → 0 < a →
      (W.cfg (.box Ω) N L a ↔ W.cfg (.box (W.rotate Θ Ω)) N L a)) ∧
    ∀ (N : ℕ) (L a T : ℝ), 0 < N → 0 < L → 0 < a → 0 < T →
      W.cfg (.box Ω) N L a → ∀ n : R3, ‖n‖ = 1 →
        let B := W.bose (.box Ω) N L a T
        let B' := W.bose (.box (W.rotate Θ Ω)) N L a T
        B.variance .area B.μ n = B'.variance .area B'.μ (Θ n)

/-- Lemmas 11.1 and 11.2 (`lem:ncri-cube`, `lem:ncri-containment`): the geometric part used by (H5).
Only accepted-cell containment is retained. The stronger neighborhood and
inner-cube inclusions are omitted; cube side arithmetic is a separate L1 node.
-/
def LemNcriContainmentStatement (W : World) : Prop :=
  ∀ (sc : Spatial) (Ω : Container) (q : ScaledParams), Ω.Valid →
    64 ≤ Ω.Rin * q.K → 2 ^ 14 ≤ Hnat Ω.Rin q.K →
    let S := W.slab sc (.box Ω) q
    ∀ (B : Set S.Cell) (Γ : (S.routes .area).Skeleton) (γ : (S.routes .area).Route),
      (S.routes .area).router B Γ = some γ → (S.routes .area).cells γ ⊆ S.active

/-- Proposition 11.7 (`prop:ncri-gain`): integrable marked group gain and its route
expectation bound in the full Chapter 9 setting. The reference direction is e3.
The route expectation and gain are abstract integrals requiring the stated construction. -/
def PropNcriGainStatement (W : World) : Prop :=
  ∀ (sc : Spatial) (Ω : Container) (q : ScaledParams), LocalSlabSetting W sc (.box Ω) q → SlabStanding W sc (.box Ω) q →
    let S := W.slab sc (.box Ω) q
    ∀ mst : ℕ, S.MarkedRegular .area mst → S.ConstructedSurgery .area q.m mst →
    ∀ (zm zp ηglob η1 p px : ℝ),
      S.H14 q.m q.M mst zm zp ηglob η1 p px →
      ∀ a ∈ Finset.Icc 1 q.m, S.groupGainIntegrable .area mst e3 a ∧
        S.routeAreaExpectation mst (Cerr q.t) a ≤ S.groupGain .area mst e3 S.μm a

/-- Proof of Corollary 11.8 (`cor:ncri-slab-gain`): LC-11.8, positivity under accepted-route averaging.
Reading: the identification of projected polygon area is included in the route area functional.
The standing setting and constructed positive group count are explicit; no
off-setting or zero-group averaging identity is imported.
-/
def LCAreaAverageStatement (W : World) : Prop :=
  ∀ (sc : Spatial) (Ω : Container) (q : ScaledParams), Ω.Valid → Standing W sc (.box Ω) q →
    let S := W.slab sc (.box Ω) q
    ∀ mst : ℕ, 1 ≤ q.m → S.ConstructedSurgery .area q.m mst →
    ∀ b : ℝ, 0 ≤ b →
      (∀ (B : Set S.Cell) (Γ : (S.routes .area).Skeleton) (γ : (S.routes .area).Route),
        (S.routes .area).router B Γ = some γ →
          b ≤ (S.routes .area).area γ - Cerr q.t * (S.routes .area).length γ) →
      (∀ a ∈ Finset.Icc 1 q.m, b * S.acceptance .area mst S.μ a ≤
        S.routeAreaExpectation mst (Cerr q.t) a) ∧
      S.totalAcceptance .area mst S.μ =
        (1 / (q.m : ℝ)) * ∑ a ∈ Finset.Icc 1 q.m, S.acceptance .area mst S.μ a

/-- Lemma 11.10 (`lem:ncri-dilation`): selected configuration and scalar directional
inertia/variance scaling. The full tensor identities and fraction invariance
are not asserted by this projection. -/
def LemNcriDilationStatement (W : World) : Prop :=
  ∀ Ω : Container, Ω.Valid → ∀ (N : ℕ) (L a s T : ℝ),
    0 < N → 0 < L → 0 < a → 0 < s → 0 < T →
    (W.cfg (.box Ω) N L a ↔ W.cfg (.box Ω) N (L / s) (a / s)) ∧
    (W.cfg (.box Ω) N L a →
      let B := W.bose (.box Ω) N L a T
      let B' := W.bose (.box Ω) N (L / s) (a / s) (s ^ 2 * T)
      ∀ n x0 : R3, ‖n‖ = 1 →
        B.inertia n x0 = s ^ 2 * B'.inertia n x0 ∧
        B.classicalInertia n x0 = s ^ 2 * B'.classicalInertia n x0 ∧
        B.variance .area B.μ n = s ^ 4 * B'.variance .area B'.μ n)

end SFLean.Skeleton
