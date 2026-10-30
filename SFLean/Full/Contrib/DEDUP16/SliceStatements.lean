module

public import SFLean.W.DEDUP16.Slices

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Topology ENNReal

namespace SFLean.Full.Contrib.DEDUP16

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.DEDUP16

/-- Inside slices of the Lipschitz color product belong to the retained Dirichlet core closure. -/
def InsideSliceDomainStatement : Prop :=
  ∀ g : Geometry, geometryValid g → ∀ (r : ℝ) (J : ℕ) (O : Set Point),
    IsOpen O → ∀ m (hm : masksValid g O m) (j : Fin (J+1)) (u : Jet g J),
    u ∈ formDomain g r J univ true →
      ∀ᵐ Z ∂configLaw g (J-j.val),
        coordinateJetSlice (insideCoordinates j) (insideIndex j)
          (SFLean.Full.W.AFD27.colorJet hm (SFLean.Full.W.THW071.firstLabels J j.val) u) Z ∈
            formDomain g r j.val O true

/-- Outside slices keep the physical walls and same-color hard-core exclusions. -/
def OutsideSliceDomainStatement : Prop :=
  ∀ g : Geometry, geometryValid g → ∀ (r : ℝ) (J : ℕ) (O : Set Point),
    IsOpen O → ∀ m (hm : masksValid g O m) (j : Fin (J+1)) (u : Jet g J),
    u ∈ formDomain g r J univ true →
      ∀ᵐ Z ∂configLaw g j.val,
        coordinateJetSlice (outsideCoordinates j) (outsideIndex j)
          (SFLean.Full.W.AFD27.colorJet hm (SFLean.Full.W.THW071.firstLabels J j.val) u) Z ∈
            formDomain g r (J-j.val) univ true

/-- The conditional color kernel has the matrix elements of its explicit slice ensemble. -/
def ColorSlicePairingStatement : Prop :=
  ∀ (g : Geometry) (J a b : ℕ) (O : Set Point) m (hm : masksValid g O m)
    (σ : State g J), spectralStateValid σ → finiteKinetic σ →
    ∀ (j : Fin (J+1)) (w : ℝ), 0 < w →
    ∀ (F : Config a × Config b → Config J),
    MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J) →
    ∀ (ι : Fin a → Fin J) (ρ : State g a), spectralStateValid ρ →
    (∀ᵐ X ∂configLaw g a, ∀ᵐ Y ∂configLaw g a,
      Integrable (fun Z => sectorKernel σ m j.val (F (X,Z)) (F (Y,Z))) (configLaw g b) ∧
      stateKernel ρ X Y = (∫ Z, sectorKernel σ m j.val (F (X,Z)) (F (Y,Z))
        ∂configLaw g b) / (w : ℂ)) →
    ∀ u v : Scalar g a, statePair ρ u v =
      ∫ z, inner ℂ u (colorSliceEnsemble hm σ j w F ι z).1 *
        inner ℂ (colorSliceEnsemble hm σ j w F ι z).1 v
          ∂Measure.count.prod (configLaw g b)

end SFLean.Full.Contrib.DEDUP16
