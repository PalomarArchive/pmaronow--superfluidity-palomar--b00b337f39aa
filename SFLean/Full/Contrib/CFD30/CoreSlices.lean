module

public import SFLean.W.DEDUP16.Slices

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.CFD30

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.DEDUP16

/-- Inside slices after Lipschitz coloring, for a parent compact smooth vector. -/
def InsideCoreSlicesStatement : Prop :=
  ∀ g : Geometry, geometryValid g → ∀ (r : ℝ) (J : ℕ) (O : Set Point),
    IsOpen O → ∀ m (hm : masksValid g O m) (j : Fin (J+1)) (u : Jet g J),
    u ∈ smoothCore g r J univ true →
      ∀ᵐ Z ∂configLaw g (J-j.val),
        coordinateJetSlice (insideCoordinates j) (insideIndex j)
          (SFLean.Full.W.AFD27.colorJet hm (SFLean.Full.W.THW071.firstLabels J j.val) u) Z ∈
            formDomain g r j.val O true

/-- Outside slices after Lipschitz coloring, for a parent compact smooth vector. -/
def OutsideCoreSlicesStatement : Prop :=
  ∀ g : Geometry, geometryValid g → ∀ (r : ℝ) (J : ℕ) (O : Set Point),
    IsOpen O → ∀ m (hm : masksValid g O m) (j : Fin (J+1)) (u : Jet g J),
    u ∈ smoothCore g r J univ true →
      ∀ᵐ Z ∂configLaw g j.val,
        coordinateJetSlice (outsideCoordinates j) (outsideIndex j)
          (SFLean.Full.W.AFD27.colorJet hm (SFLean.Full.W.THW071.firstLabels J j.val) u) Z ∈
            formDomain g r (J-j.val) univ true

end SFLean.Full.Contrib.CFD30
