module

public import SFLean.Full.Contrib.RESID4.Native
public import SFLean.W.MGX122.CellBounds

@[expose] public section

noncomputable section
open MeasureTheory Set Function
open scoped ContDiff BigOperators

namespace SFLean.Full.Contrib.RESID403
open SFLean.Full.Fix2.SAND SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.RESID309 SFLean.Full.W.OPW020

/-- A bounded Euclidean extension of the scalar sector, with uniform control of
its smooth representatives and derivatives. This is independent of any grid. -/
def NativeEuclideanExtensionStatement : Prop :=
  ∀ a : CMM.Application, a.Valid → ∀ σ : Assignment a.q.N (a.nstar + 1),
    ∃ R K : ℝ, 0 < R ∧ 0 ≤ K ∧
      ∃ T : SectorSpace a.geometry σ →L[ℂ]
          Lp ℂ 2 (standardLaw (Fin (3 * a.q.N) → ℝ)),
        ∀ z ∈ sectorSmoothCore a.geometry (pathCharts a) σ,
          ∃ f : (Fin (3 * a.q.N) → ℝ) → ℂ,
            ContDiff ℝ ∞ f ∧ support f ⊆ realScaledCube (3 * a.q.N) 0 R ∧
            ∃ hf : MemLp f 2 (standardLaw _),
            ∃ hg : ∀ i, MemLp (complexDerivative f i) 2 (standardLaw _),
              T (z none) = hf.toLp f ∧ ‖z none‖ ^ 2 ≤ ‖hf.toLp f‖ ^ 2 ∧
              (∑ i, ‖(hg i).toLp (complexDerivative f i)‖ ^ 2) ≤
                K * regularizedValue a σ z

end SFLean.Full.Contrib.RESID403
