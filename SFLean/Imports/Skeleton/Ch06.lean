module

public import SFLean.Statements.Skeleton.Hypotheses

@[expose] public section

noncomputable section
open MeasureTheory Real
namespace SFLean.Skeleton

/-- Proposition 6.6(c) (`prop:routes-nominal`): shared exponential excess bounds. -/
def NominalHolds (W : World) (R Rc : ℕ) (κ ξ C : ℝ) : Prop :=
  ∀ (sc : Spatial) (d : Domain) (q : ScaledParams), d.Valid → FamilyLarge d q →
    let r := (W.slab sc d q).routes d.observable
    SkeletonMeasurable r R Rc ∧ IsProbabilityMeasure r.law ∧ r.geometric (familyScale d q) ∧
    (∫⁻ Γ, ∫⁻ Γ', ENNReal.ofReal (exp (κ * r.encounter R Γ Γ')) ∂r.law ∂r.law) ≤
      ENNReal.ofReal (1 + C / familyScale d q) ∧
    (∫⁻ Γ, ∫⁻ Γ', ENNReal.ofReal (exp (ξ * r.componentEncounter Rc Γ Γ')) ∂r.law ∂r.law) ≤
      ENNReal.ofReal (1 + C / familyScale d q)

/-- Proposition 6.6(c) and the finite-walk definitions of Section 6 (`prop:routes-nominal`):
the shared moment bounds with their measurable count data. Only the selected
closed-walk/simple-cycle geometric predicate is retained from parts (a),(b);
their remaining length, anchor, occurrence and area conclusions are omitted.
-/
def PropRoutesNominalStatement (W : World) : Prop :=
  ∀ R Rc : ℕ, 1 ≤ Rc → ∃ κ ∈ Set.Ioc 0 1, ∃ ξ ∈ Set.Ioc 0 1,
    ∃ C : ℝ, NominalHolds W R Rc κ ξ C

/-- Proposition 6.15 (`prop:routes-router`): conclusions with fixed numerical acceptance constant. -/
def RouterHolds (W : World) (Cacc : ℝ) : Prop :=
  ∀ (sc : Spatial) (d : Domain) (q : ScaledParams), d.Valid → FamilyLarge d q →
    let S := W.slab sc d q
    let r := S.routes d.observable
    letI : MeasurableSpace (Option r.Route) := r.instOutput
    letI : MeasurableSpace (Finset S.Cell) := r.instEnvironment
    RouterMeasurable r ∧ StandardBorelSpace r.Skeleton ∧ r.componentLocal ∧ (∀ B : Set S.Cell, Measurable (r.router B)) ∧
    (∀ (B : Set S.Cell) (Γ : r.Skeleton) (γ : r.Route), r.router B Γ = some γ →
      (r.cells γ : Set S.Cell) ⊆ Bᶜ ∧ 0 < r.length γ ∧
      (match d with
      | .torus => 1 ≤ r.hom1 γ ∧ (r.cells γ : Set S.Cell) ⊆ (S.active : Set S.Cell)
      | .box _ => (r.length γ : ℝ) ≤ 124 * nH (familyScale d q) ∧
          (nH (familyScale d q) : ℝ) ^ 2 / 250 ≤ r.area γ)) ∧
    (∀ (b : Measure (Finset S.Cell)) (p : ℝ), IsProbabilityMeasure b →
      0 ≤ p → p ≤ 1 / 1458 → RareEnvironment b p →
      (∫⁻ B, r.law {Γ | r.router (B : Set S.Cell) Γ = none} ∂b) ≤ ENNReal.ofReal (Cacc * p))

/-- Proposition 6.15 (`prop:routes-router`): p0 is numerical and Cacc is absolute. -/
def PropRoutesRouterStatement (W : World) : Prop :=
  ∃ Cacc : ℝ, 0 ≤ Cacc ∧ RouterHolds W Cacc

/-- Lemma 6.16 (`lem:routes-stability`): all three pair clauses with shell and perturbation one.
Positive length and component locality enter through the geometric and locality predicates.
-/
def LemRoutesStabilityStatement (W : World) : Prop :=
  ∀ (sc : Spatial) (d : Domain) (q : ScaledParams), d.Valid → FamilyLarge d q →
    let r := (W.slab sc d q).routes d.observable
    r.geometric (familyScale d q) → r.componentLocal →
    ∀ R Rc : ℕ, R + 2 ≤ Rc → r.pairStability R Rc (54 * (2 * (R : ℝ) + 1) ^ 3)

/-- Corollary 6.19 (`cor:routes-final`): excess estimate for independent finite environments.
Reading: this is the positive-constant specialization of Proposition 6.6(c)
used by Step3 after a positive enlargement of its finite C. Finite environment
laws are the specialization used by L1; no assertion for nonpositive coefficients is made.
The measurable nonnegative exponential integral records both expectation and finiteness.
-/
def CorRoutesFinalStatement (W : World) : Prop :=
  ∀ (R Rc : ℕ) (κ ξ C : ℝ), 1 ≤ Rc → κ ∈ Set.Ioc 0 1 → ξ ∈ Set.Ioc 0 1 →
    0 < C → NominalHolds W R Rc κ ξ C →
    ∀ (sc : Spatial) (d : Domain) (q : ScaledParams), d.Valid → FamilyLarge d q →
      let r := (W.slab sc d q).routes d.observable
      letI : MeasurableSpace (Finset (W.slab sc d q).Cell) := r.instEnvironment
      ∀ (ε c p : ℝ) (b : Measure (Finset (W.slab sc d q).Cell)),
        0 ≤ ε → 0 ≤ c → 0 ≤ p → 2 * ε ≤ κ →
        (2 * (Rc : ℝ) + 1) ^ 6 * p * exp c ≤ exp (-2) → 2 * zeta Rc p c ≤ ξ →
        IsProbabilityMeasure b → RareEnvironment b p →
        (∫⁻ B, ∫⁻ Γ, ∫⁻ Γ', ENNReal.ofReal (exp (ε * r.encounter R Γ Γ' +
          c * r.overlap Rc B Γ Γ')) ∂r.law ∂r.law ∂b) ≤
          ENNReal.ofReal (1 + C / familyScale d q)

end SFLean.Skeleton
