module

public import SFLean.W.THX006.Ensemble

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SFLean.Full.Contrib.ACAL20

open SFLean.Full.Thermal.Energy

/-- Matrix elements of the slice covariance identify its concrete integral kernel. -/
def SliceKernelIdentificationStatement : Prop :=
  ∀ (g : Geometry) (i k : ℕ) (σ : State g (i+k)), spectralStateValid σ →
    ∀ ρ : State g i, spectralStateValid ρ →
      (∀ u v : Scalar g i, statePair ρ u v =
        ∫ z, inner ℂ u (SFLean.Full.W.THX006.sliceEnsemble g i k σ z).1 *
          inner ℂ (SFLean.Full.W.THX006.sliceEnsemble g i k σ z).1 v
          ∂Measure.count.prod (configLaw g k)) →
      ∀ᵐ X ∂configLaw g i, ∀ᵐ Y ∂configLaw g i,
        stateKernel ρ X Y =
          ∫ Z, stateKernel σ (joinConfig (Nat.le_add_right i k) X Z)
            (joinConfig (Nat.le_add_right i k) Y Z) ∂configLaw g ((i+k)-i)

end SFLean.Full.Contrib.ACAL20
