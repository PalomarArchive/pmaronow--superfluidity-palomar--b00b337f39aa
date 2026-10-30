module

public import SFLean.Full.Contrib.CMM07.SpectralGaps

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators Topology

namespace SFLean.Full.Contrib.RESID309
open SFLean.Full.Fix2.SAND SFLean.Full.Thermal.Sandwich

def regularizedValue (a : CMM.Application)
    (σ : Assignment a.q.N (a.nstar + 1))
    (z : SectorJet (d := 3) a.geometry σ) : ℝ :=
  W.F2SAN001.sectorJetValue a.geometry 3 σ z +
    (1 - sectorGap a.geometry σ) * ‖z none‖ ^ 2

/-- Quantitative finite coordinates for the native closed graph core.
The scalar low modes are retained among the coordinates. -/
def NativeFiniteCoordinateStatement : Prop :=
  ∀ a : CMM.Application, a.Valid → ∀ σ : Assignment a.q.N (a.nstar + 1),
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      ∃ F : SectorJet (d := 3) a.geometry σ →ₗ[ℂ] (Fin (n ^ (3 * a.q.N)) → ℂ),
        ∀ z ∈ closure (sectorSmoothCore a.geometry (pathCharts a) σ),
          F z = 0 → (n : ℝ) ^ 2 / C * ‖z none‖ ^ 2 ≤ regularizedValue a σ z

/-- The geometric estimate is required only for the specified smooth tests.
Continuity supplies the extension to their graph closure. -/
def NativeSmoothCellEstimateStatement : Prop :=
  ∀ a : CMM.Application, a.Valid → ∀ σ : Assignment a.q.N (a.nstar + 1),
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      ∃ F : SectorJet (d := 3) a.geometry σ →L[ℂ] (Fin (n ^ (3 * a.q.N)) → ℂ),
        ∀ z ∈ sectorSmoothCore a.geometry (pathCharts a) σ,
          ‖z none‖ ^ 2 ≤ C / (n : ℝ) ^ 2 * regularizedValue a σ z +
            ∑ j, ‖F z j‖ ^ 2

end SFLean.Full.Contrib.RESID309
