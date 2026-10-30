module

public import SFLean.W.RESID311.Coordinates

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology ContDiff

namespace SFLean.Full.Contrib.RESID404
open SFLean.Full.Defs.Paths
open SFLean.Full.Fix2.SAND
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.RESID311

/-- Descent of a single compact native test and its pointwise coordinate derivatives. -/
def DescentStatement : Prop :=
  ∀ (a : CMM.Application), a.Valid → ∀ (L : Length),
    a.q.geometry = .torus L → ∀ (σ : Assignment a.q.N (a.nstar + 1))
    (f : Start a.q.N → ℂ),
    ContDiff ℝ ∞ (fun y : Start a.q.N => f (fun i => (pathCharts a).project (y i))) →
    HasCompactSupport f → tsupport f ⊆ colorAllowed a.geometry σ →
    ∃ g : Flat a.q.N L → ℂ,
      ContDiff ℝ ∞ (fun y => g (BHYP.periodicProject (Direction a.q.N) L y)) ∧
      HasCompactSupport g ∧ tsupport g ⊆ allowed a L σ ∧
      (∀ x, g x = f (RESID311.representative a.q.N L x)) ∧
      (∀ p x, BHYP.periodicDerivative (Direction a.q.N) L g p x =
        liftedDerivative (pathCharts a) f p (RESID311.representative a.q.N L x)) ∧
      (∀ p x, x ∉ allowed a L σ → BHYP.periodicDerivative (Direction a.q.N) L g p x = 0)

/-- A compact native representative of one smooth quotient test and its derivatives. -/
def RepresentativeStatement : Prop :=
  ∀ (a : CMM.Application), a.Valid → ∀ (L : Length),
    a.q.geometry = .torus L → ∀ (σ : Assignment a.q.N (a.nstar + 1))
    (g : Flat a.q.N L → ℂ),
    ContDiff ℝ ∞ (fun y => g (BHYP.periodicProject (Direction a.q.N) L y)) →
    HasCompactSupport g → tsupport g ⊆ allowed a L σ →
    ∃ f : Start a.q.N → ℂ,
      ContDiff ℝ ∞ (fun y : Start a.q.N => f (fun i => (pathCharts a).project (y i))) ∧
      HasCompactSupport f ∧ tsupport f ⊆ colorAllowed a.geometry σ ∧
      (∀ x, f (RESID311.representative a.q.N L x) = g x) ∧
      (∀ p x, liftedDerivative (pathCharts a) f p (RESID311.representative a.q.N L x) =
        BHYP.periodicDerivative (Direction a.q.N) L g p x)

end SFLean.Full.Contrib.RESID404
