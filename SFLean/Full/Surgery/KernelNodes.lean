module

public import SFLean.Full.Surgery.Reuse

@[expose] public section

/-! Measurable coordinate refresh, finite selection and coherent likelihoods. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace SFLean.Full.Surgery

/-- Joint finite-coordinate integration with a parameter and frozen coordinates. -/
def ParametricMarginalStatement : Prop :=
  FiniteProductStatement → BoundedNormalizeStatement →
  ∀ {E P I : Type} [MeasurableSpace E] [MeasurableSpace P]
    [Fintype I] [DecidableEq I] (K : I → Kernel E P),
    (∀ i e, K i e Set.univ ≠ ⊤) → ∀ (S : Finset I) (f : E × (I → P) → ℝ≥0∞),
    Measurable f → Measurable (fun z : E × (I → P) =>
      lmarginal (fun i => K i z.1) S (fun ω => f (z.1,ω)) z.2)

variable {E C P G : Type} [MeasurableSpace E] [MeasurableSpace P]
  [MeasurableSpace G] [DecidableEq C] [MeasurableSpace (Finset C)]

namespace Family
variable (D : Family E C P G)

/-- The rates retain rooted routes and the original group counts. -/
def RouteMeasurable : Prop :=
  ∀ (B : Finset C) (γ : Option (SFLean.Surgery.Route D.geom)),
    MeasurableSet {Γ | D.router.route B Γ = γ}

/-- Selected-block normalizers on each stratum are measurable and finite. -/
def BlockNormalizerStatement : Prop :=
  D.Input → ParametricMarginalStatement → FiniteProductStatement →
  BoundedNormalizeStatement → ∀ (ij : Finset ℕ × Finset ℕ)
    (τ : ij.1 ≃ ij.2) (S : Finset ij.1),
      Measurable (fun z : D.Stratum ij × (ij.1 → (Unit ⊕ P)) =>
        (D.tableFiber z.1.1 ij).ZS τ S z.2) ∧
      ∀ z : D.Stratum ij × (ij.1 → (Unit ⊕ P)),
        (D.tableFiber z.1.1 ij).ZS τ S z.2 ≠ ⊤

/-- Explicit accepted action, with a zero branch on exceptional exposed data. -/
def acceptedAct (B : Set E) (a : ℕ) (Γ : G) (x : D.State)
    (f : D.State → ℝ≥0∞) : ℝ≥0∞ :=
  if D.exposed x ∈ B then
    ∑ u : SFLean.Surgery.LabeledRoute D.geom (D.rows (D.exposed x)) a,
      (D.fiber (D.exposed x)).qAct u.selected u.perm
        (fun τ => u.R D.router τ Γ)
        (fun τ ω => f (D.embed (D.exposed x) ⟨τ,ω⟩))
        (D.decode x).matching (D.decode x).paths
  else 0

/-- Joint tests: finite sums on each row/anchor/group stratum, then countable pasting. -/
def SelectedActionMeasurableStatement : Prop :=
  D.Input → D.CodingHolds → D.RouteMeasurable →
  ParametricMarginalStatement → FiniteProductStatement → BoundedNormalizeStatement →
  D.BlockNormalizerStatement → ∀ B : Set E, MeasurableSet B → ∀ a,
    ∀ f : D.State → ℝ≥0∞, Measurable f →
      Measurable (fun z : G × D.State => D.acceptedAct B a z.1 z.2 f)

/-- A kernel realizes all the tests simultaneously; no independent density choices. -/
def AcceptedKernelStatement : Prop :=
  D.Input → D.CodingHolds → D.SelectedActionMeasurableStatement →
  ParametricMarginalStatement → FiniteProductStatement → BoundedNormalizeStatement →
  D.BlockNormalizerStatement → D.RouteMeasurable →
  ∀ (κ : Kernel E D.State) (B : Set E),
    (D.view κ B (fun _ => 0)).MatchingLaws →
    SFLean.SkeletonB.GoodSetLaws (D.view κ B (fun _ => 0)) →
    FixedFiberStatement (D.view κ B (fun _ => 0)) →
    ∃ q : ℕ → Kernel (G × D.State) D.State, (D.view κ B q).ConstructionLaws

/-- Measurable finite incoming sums, using the same normalizers as the action. -/
def IncomingMeasurableStatement : Prop :=
  D.Input → D.CodingHolds → D.RouteMeasurable → D.BlockNormalizerStatement →
  ParametricMarginalStatement → FiniteProductStatement → BoundedNormalizeStatement →
  ∀ a, Measurable (fun z : G × D.State =>
    ∑ u : SFLean.Surgery.LabeledRoute D.geom (D.rows (D.exposed z.2)) a,
      SFLean.Surgery.incoming (D.rows (D.exposed z.2)) (D.fiber (D.exposed z.2))
        D.router u z.1 (D.decode z.2).matching (D.decode z.2).paths)

/-- Measurable finite outgoing sums; the denominator is positive on nonzero terms. -/
def OutgoingMeasurableStatement : Prop :=
  D.Input → D.CodingHolds → D.RouteMeasurable →
  ∀ a, Measurable (fun z : G × D.State =>
    ∑ u : SFLean.Surgery.LabeledRoute D.geom (D.rows (D.exposed z.2)) a,
      u.R D.router (D.decode z.2).matching z.1)

/-- Extend the explicit completed likelihood by one on the exceptional fibers. -/
def LikelihoodMeasurableStatement : Prop :=
  D.Input → D.CodingHolds → D.RouteMeasurable →
  D.IncomingMeasurableStatement → D.OutgoingMeasurableStatement →
  D.BlockNormalizerStatement → ParametricMarginalStatement →
  FiniteProductStatement → BoundedNormalizeStatement →
  ∀ (κ : Kernel E D.State) (B : Set E) (q : ℕ → Kernel (G × D.State) D.State),
    MeasurableSet B →
      (∀ a, Measurable (Function.uncurry ((D.view κ B q).likelihood a))) ∧
      (∀ a, Measurable ((D.view κ B q).groupDensity a)) ∧
      Measurable (D.view κ B q).density

end Family

/-- Completion, mixing, and fixed-E reverse identities after joint measurability. -/
def JointKernelStatement (S : SFLean.SkeletonB.SurgeryModel) : Prop :=
  (∀ a, Measurable (Function.uncurry (S.likelihood a))) →
  (∀ a, Measurable (S.groupDensity a)) → Measurable S.density →
  FixedFiberStatement S → SFLean.SkeletonB.JointConstructionStatement S

end SFLean.Full.Surgery
