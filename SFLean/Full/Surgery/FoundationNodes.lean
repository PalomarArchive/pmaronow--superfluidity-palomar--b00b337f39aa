module

public import SFLean.Full.Surgery.Family

@[expose] public section

/-! Closed leaves for countable strata, pointwise finite products and matching laws. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace SFLean.Full.Surgery

/-- Normalize by max(1,mass), retaining an exact recovery formula. -/
def BoundedNormalizeStatement : Prop :=
  ∀ {E P : Type} [MeasurableSpace E] [MeasurableSpace P]
    (K : Kernel E P), (∀ e, K e Set.univ ≠ ⊤) →
    ∃ H : Kernel E P, IsFiniteKernel H ∧
      ∀ e, H e = (max 1 (K e Set.univ))⁻¹ • K e ∧
        K e = max 1 (K e Set.univ) • H e

/-- Finite products need only pointwise finiteness, including zero masses. -/
def FiniteProductStatement : Prop :=
  BoundedNormalizeStatement →
  ∀ {E P I : Type} [MeasurableSpace E] [MeasurableSpace P] [Fintype I]
    (K : I → Kernel E P), (∀ i e, K i e Set.univ ≠ ⊤) →
    ∃ H : Kernel E (I → P), ∀ e, H e = Measure.pi (fun i => K i e)

/-- Jointly measurable bounded checks restrict a pointwise finite kernel. -/
def CheckedKernelStatement : Prop :=
  ∀ {E P : Type} [MeasurableSpace E] [MeasurableSpace P]
    (K : Kernel E P), (∀ e, K e Set.univ ≠ ⊤) →
    ∀ w : E × P → ℝ≥0∞, Measurable w → (∀ z, w z ≤ 1) →
      ∃ H : Kernel E P, (∀ e, H e = (K e).withDensity (fun x => w (e,x))) ∧
        ∀ e, H e Set.univ ≠ ⊤

variable {E C P G : Type} [MeasurableSpace E] [MeasurableSpace P]
  [MeasurableSpace G] [DecidableEq C] [MeasurableSpace (Finset C)]

namespace Family
variable (D : Family E C P G)

/-- Measurable coding conclusions, separated from the raw table assumptions. -/
def CodingHolds : Prop :=
  StandardBorelSpace D.State ∧ Measurable D.exposed ∧
  (∀ e, Measurable (D.embed e)) ∧
  (∀ i, Measurable (fun x => D.matchingCode x i)) ∧
  (∀ i, Measurable (fun x => D.pathCode x i))

/-- Countable disjoint unions and the equality of exposed label sets. -/
def StateCodingStatement : Prop := D.Input → D.CodingHolds

abbrev Stratum (ij : Finset ℕ × Finset ℕ) :=
  {e : E // (D.rowLabels e, D.slotLabels e) = ij}

/-- Fixed original-label coordinates on a single finite stratum. -/
def tableFiber (e : E) (ij : Finset ℕ × Finset ℕ) :
    SFLean.Surgery.Fiber ij.1 ij.2 (Unit ⊕ P) where
  K i j := D.pathKernel ((e,i),j)
  permitted i j := D.permitted e i j
  ok i k := D.check e i k

/-- The interacting matching sum is a kernel on each fixed label stratum. -/
def StratumMeasureStatement : Prop :=
  D.Input → FiniteProductStatement → BoundedNormalizeStatement → CheckedKernelStatement →
  ∀ ij : Finset ℕ × Finset ℕ,
    ∃ H : Kernel (D.Stratum ij) (SFLean.Surgery.State ij.1 ij.2 (Unit ⊕ P)),
      ∀ e, H e = ∑ τ : ij.1 ≃ ij.2,
        ((D.tableFiber e.1 ij).M τ).map (fun ω => ⟨τ,ω⟩)

/-- Unnormalized measure on actual original-label global states. -/
def rawLaw (e : E) : Measure D.State :=
  ∑ τ : D.Rows e ≃ D.Slots e,
    ((D.fiber e).M τ).map (fun ω => D.embed e ⟨τ,ω⟩)

def RawKernelHolds (H : Kernel E D.State) : Prop := ∀ e, H e = D.rawLaw e

/-- Push forward each stratum and paste the countable family. -/
def PastedMatchingStatement : Prop :=
  D.Input → D.CodingHolds → D.StratumMeasureStatement →
  FiniteProductStatement → BoundedNormalizeStatement → CheckedKernelStatement →
    ∃ H : Kernel E D.State, D.RawKernelHolds H

/-- A single probability version; on null exposed fibers it may use a fixed state. -/
def ConditionalHolds (κ : Kernel E D.State) : Prop :=
  IsMarkovKernel κ ∧ ∀ᵐ e ∂D.ν, κ e = ((D.fiber e).μE).map (D.embed e)

/-- Normalize the pasted kernel; derive a default state from its nonzero mass. -/
def NormalizeMatchingStatement : Prop :=
  D.Input → D.CodingHolds → ∀ H : Kernel E D.State, D.RawKernelHolds H →
    ∃ κ : Kernel E D.State, D.ConditionalHolds κ

/-- Reconstruction and concentration use the explicit projection, not a new law. -/
def DisintegrationStatement : Prop :=
  D.Input → D.CodingHolds → ∀ κ : Kernel E D.State, D.ConditionalHolds κ →
    (κ ∘ₘ D.ν).map D.exposed = D.ν ∧
      SFLean.Variance.DisintegrationHolds (κ ∘ₘ D.ν) D.exposed κ

/-- Translate the canonical data to the frozen matching-system vocabulary. -/
def ViewMatchingStatement : Prop :=
  D.Input → D.CodingHolds → D.DisintegrationStatement →
  ∀ κ : Kernel E D.State, D.ConditionalHolds κ → ∀ B q,
    (D.view κ B q).MatchingLaws

/-- The physical package supplies tables; this target supplies their law and Borel model. -/
def MatchingRealizationStatement : Prop :=
  D.Input → ∃ κ : Kernel E D.State, D.ConditionalHolds κ ∧
    ∀ B q, (D.view κ B q).MatchingLaws

theorem assemble_matching
    (hcap : BoundedNormalizeStatement) (hprod : FiniteProductStatement)
    (hcheck : CheckedKernelStatement) (hcode : D.StateCodingStatement)
    (hstratum : D.StratumMeasureStatement) (hpaste : D.PastedMatchingStatement)
    (hnorm : D.NormalizeMatchingStatement) (hdis : D.DisintegrationStatement)
    (hview : D.ViewMatchingStatement) : D.MatchingRealizationStatement := by
  intro hD
  have hc := hcode hD
  obtain ⟨H,hH⟩ := hpaste hD hc hstratum hprod hcap hcheck
  obtain ⟨κ,hκ⟩ := hnorm hD hc H hH
  exact ⟨κ,hκ,hview hD hc hdis κ hκ⟩

end Family
end SFLean.Full.Surgery
