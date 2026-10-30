module

public import SFLean.Full.Contrib.AFD.Dict

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.AFD15
open SFLean.Full.Thermal.Energy

/-- The finite-family Peierls bound for the native minmax heat sum. -/
def FiniteFormHeatTraceStatement : Prop :=
  ∀ q : SFLean.Full.Contrib.SUPT.Job,
    parametersValid (AFD.energy q) →
    ∀ j : ℕ, 0 < j → ∀ W : Point → ℝ, boundedField W →
    ∀ (I : Type) [Fintype I] (v : I → Jet (AFD.energy q).geometry j),
      (∀ i, v i ∈ formDomain (AFD.energy q).geometry (radius (AFD.energy q)) j univ true) →
      Orthonormal ℂ (fun i => (v i).1) →
      (∑ i, ENNReal.ofReal (Real.exp (-fieldEnergy W (v i) / q.T.val))) ≤
        partition (AFD.energy q) j W

end SFLean.Full.Contrib.AFD15
