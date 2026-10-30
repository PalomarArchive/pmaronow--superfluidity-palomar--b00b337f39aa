module

public import SFLean.W.AFD27.ColorJets

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace SFLean.Full.Contrib.RESID223

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

/-- Approximate the all-inside Lipschitz product of a smooth core jet by
retained smooth core jets. This node has no discarded coordinates. -/
def InsideMaskCoreApproximationStatement : Prop :=
  ∀ g : Geometry, geometryValid g → ∀ (r : ℝ) (O : Set Point),
    IsOpen O → ∀ m (hm : masksValid g O m) (i : ℕ), 0 < i →
    ∀ u : Jet g i, u ∈ smoothCore g r i univ true →
      ∃ v : ℕ → Jet g i,
        (∀ n, v n ∈ smoothCore g r i O true) ∧
        Tendsto v atTop (𝓝 (SFLean.Full.W.AFD27.colorJet hm Finset.univ u))

end SFLean.Full.Contrib.RESID223
