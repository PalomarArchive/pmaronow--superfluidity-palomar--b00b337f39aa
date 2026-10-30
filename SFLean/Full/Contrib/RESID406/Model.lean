module

public import SFLean.W.RESID310.Carrier
public import SFLean.W.RESID311.Carrier
public import SFLean.W.RESID311.Pairings
public import SFLean.Full.Contrib.RESID313.Native

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators

namespace SFLean.Full.Contrib.RESID406
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Sandwich

def potential (a : CMM.Application) (W : R3 → ℝ)
    (σ : Assignment a.q.N (a.nstar + 1)) (X : Start a.q.N) : ℝ :=
  sectorGap a.geometry σ - ∑ i, W (X i)

def euclideanPotential (a : CMM.Application) (W : R3 → ℝ)
    (σ : Assignment a.q.N (a.nstar + 1)) : BHYP.Euclidean (Direction a.q.N) → ℝ :=
  fun x => potential a W σ (SFLean.Full.W.RESID310.unflatten a.q.N x)

def periodicPotential (a : CMM.Application) (W : R3 → ℝ) (L : Length)
    (σ : Assignment a.q.N (a.nstar + 1)) : RESID311.Flat a.q.N L → ℝ :=
  fun x => potential a W σ (RESID311.representative a.q.N L x)

end SFLean.Full.Contrib.RESID406
