module

public import SFLean.Statements.Skeleton.Hypotheses

@[expose] public section

noncomputable section
open MeasureTheory Filter Real
open scoped ENNReal
namespace SFLean.Skeleton

/-- Lemma 9.9 (`lem:slab-insertion`): both estimates for every separated exposed value.
The constant is a real number; its positive enlargement is a separate proof obligation.
-/
def LemSlabInsertionHolds (W : World) (sc : Spatial) (t Ct : ℝ) : Prop :=
  ∀ (d : Domain) (q : ScaledParams), q.t = t → LocalSlabSetting W sc d q → SlabStanding W sc d q →
  ∀ E : (W.slab sc d q).Exp, (W.slab sc d q).separated (sc.b0 * (q.D d) ^ (-(1 / 3 : ℝ))) E →
    -- (9.10) `eq:slab-one-opponent`
    (∀ i ∈ (W.slab sc d q).rows E, ∀ j ∈ (W.slab sc d q).slots E,
      ENNReal.ofReal (zminus t) ≤ (W.slab sc d q).kern E i j Set.univ →
      ∀ k ∈ (W.slab sc d q).rows E, k ≠ i → ∀ j' ∈ (W.slab sc d q).slots E, j' ≠ j →
      ∀ ω' ∈ (W.slab sc d q).permitted E k j',
        (W.slab sc d q).kern E i j {ω | ¬ (W.slab sc d q).pass E i k ω ω'} ≤
          ENNReal.ofReal (Ct * (q.D d) ^ (-(1 / 4 : ℝ))) * (W.slab sc d q).kern E i j Set.univ) ∧
    -- (9.11) `eq:slab-insertion`, with `η_glob = C_int m M C_t D^{-1/4}`
    (∀ σ' : ℕ → ℕ, Set.BijOn σ' ((W.slab sc d q).rows E) ((W.slab sc d q).slots E) →
      ∀ i ∈ (W.slab sc d q).rows E, ENNReal.ofReal (zminus t) ≤ (W.slab sc d q).kern E i (σ' i) Set.univ →
      ∀ I' ⊆ (W.slab sc d q).rows E \ {i}, ∀ ω : ℕ → (W.slab sc d q).Path,
        (∀ k ∈ I', ω k ∈ (W.slab sc d q).permitted E k (σ' k)) →
        ENNReal.ofReal (1 - Cint * q.m * q.M * Ct * (q.D d) ^ (-(1 / 4 : ℝ))) *
            (W.slab sc d q).kern E i (σ' i) Set.univ ≤
          ∫⁻ ω₀, ∏ k ∈ I', {ω₁ | (W.slab sc d q).pass E i k ω₁ (ω k)}.indicator 1 ω₀
            ∂(W.slab sc d q).kern E i (σ' i))

/-- Lemma 9.9 (`lem:slab-insertion`): finite insertion constant and attained separation. -/
def LemSlabInsertionStatement (W : World) : Prop :=
  (∀ (sc : Spatial) (d : Domain) (q : ScaledParams),
    LocalSlabSetting W sc d q → SlabStanding W sc d q →
      (W.slab sc d q).ForAttainedE
        ((W.slab sc d q).separated (sc.b0 * (q.D d) ^ (-(1 / 3 : ℝ))))) ∧
  ∀ α0 : ℝ, ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∃ Ct : ℝ,
    ∀ sc : Spatial, SpatialAdmissible W sc → sc.α0 = α0 →
      LemSlabInsertionHolds W sc t Ct

/-- Corollary 9.12 (`cor:slab-system`): a threshold depending on t, D0, M and spatial constants.
It is bound before the base, useful-label bound, insertion constant, and container.
Reading: Ct is the nonnegative enlargement used for collision errors; Step5
chooses it positive. The nonempty configuration domain is the standing physical
premise and is supplied at every L1 application by ScaledInput.
-/
def CorSlabSystemThreshold (W : World) (sc : Spatial) (t D0 : ℝ) (M : ℕ) (D1 : ℝ) : Prop :=
  max D0 (2 * M / sc.ℓ) ≤ D1 ∧
  ∀ p1 H1 Ct : ℝ, p1 ∈ Set.Ioo 0 1 → 0 < H1 → 0 ≤ Ct → t ∈ Set.Ioc 0 1 →
    (∀ (d : Domain) (q : ScaledParams), UsefulSetting sc d q →
      q.t = t → D0 ≤ q.D d → (W.slab sc d q).usefulLabels H1 t) →
    LemSlabInsertionHolds W sc t Ct →
    16 ≤ qu sc.ℓ H1 * M → p1 + 2 * exp (-(qu sc.ℓ H1 * M / 8)) ≤ 1 →
    ((M : ℝ) / mstar (qu sc.ℓ H1) M ≤ 8 / qu sc.ℓ H1 ∧
      p1 + 2 * exp (-(qu sc.ℓ H1 * M / 8)) ≤ 2 * (p1 + exp (-(qu sc.ℓ H1 * M / 8)))) ∧
    ∀ (d : Domain) (q : ScaledParams), d.Valid → ScaledValid d q →
      W.cfg d q.N q.K (q.r d) →
      q.t = t → q.M = M → D1 ≤ q.D d → q.α ∈ Set.Icc (sc.α0 / 2) (2 * sc.α0) →
      q.δ < q.β → 1 ≤ q.m → (q.m : ℝ) * M ≤ sc.ℓ * q.D d / 2 →
      Cint * q.m * M * Ct * (q.D d) ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 →
      (match d with
      | .torus => 2000 ≤ q.K
      | .box Ω => W.KOmega Ω 64 ≤ q.K) →
      (W.slab sc d q).JointBound (W.slab sc d q).P H1 p1 →
      (W.slab sc d q).SlabSystemHolds q.m M (mstar (qu sc.ℓ H1) M) (zminus t) (zplus t)
        (Cint * q.m * M * Ct * (q.D d) ^ (-(1 / 4 : ℝ))) (Ct * (q.D d) ^ (-(1 / 4 : ℝ)))
        (p1 + exp (-(qu sc.ℓ H1 * M / 8))) (p1 + 2 * exp (-(qu sc.ℓ H1 * M / 8)))

/-- Corollary 9.12 (`cor:slab-system`), both geometries, kept as an import for L1 core. -/
def CorSlabSystemStatement (W : World) : Prop :=
  ∀ sc : Spatial, SpatialAdmissible W sc → ∀ (t D0 : ℝ) (M : ℕ),
    ∃ D1 : ℝ, CorSlabSystemThreshold W sc t D0 M D1

end SFLean.Skeleton
