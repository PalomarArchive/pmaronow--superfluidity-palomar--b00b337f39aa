module

public import SFLean.Full.Defs.Paths.BridgeNodes

@[expose] public section

/-! Second split of arbitrary-time bridge concatenation: finite-dimensional
Gaussian identities, finite masses, and measure determination by evaluations.
-/
noncomputable section
open MeasureTheory
namespace SFLean.Full.Defs.Paths

abbrev SplitSpace (N : ℕ) := Start N × (ContainerPath N × ContainerPath N)
def splitObservation (N n m : ℕ) (u : Fin n → Time) (v : Fin m → Time)
    (x : SplitSpace N) : Start N × ((Fin n → Start N) × (Fin m → Start N)) :=
  (x.1, (fun i => x.2.1 (u i)), (fun j => x.2.2 (v j)))
def splitBridgeMeasure (N : ℕ) (β γ : Duration) (X Z : Start N) : Measure (SplitSpace N) :=
  (configurationLebesgue N).bind (fun Y =>
    ((euclideanBridge N β X Y).prod (euclideanBridge N γ Y Z)).map (fun p => (Y, p.1, p.2)))
def SplitMeasureExtStatement : Prop :=
  ∀ (N : ℕ) (μ ν : Measure (SplitSpace N)), IsFiniteMeasure μ → IsFiniteMeasure ν →
    (∀ (n m : ℕ) (u : Fin n → Time) (v : Fin m → Time),
      μ.map (splitObservation N n m u v) = ν.map (splitObservation N n m u v)) → μ = ν
def SplitBridgeFiniteStatement : Prop :=
  ∀ (N : ℕ) (β γ : Duration) (X Z : Start N),
    IsFiniteMeasure ((euclideanBridge N (addDuration β γ) X Z).map (splitEuclidean N β γ)) ∧
    IsFiniteMeasure (splitBridgeMeasure N β γ X Z)
def SplitFiniteDimensionalStatement : Prop :=
  BridgeProjectionStatement → ∀ (N : ℕ) (β γ : Duration) (X Z : Start N)
    (n m : ℕ) (u : Fin n → Time) (v : Fin m → Time),
    ((euclideanBridge N (addDuration β γ) X Z).map (splitEuclidean N β γ)).map
      (splitObservation N n m u v) =
    (splitBridgeMeasure N β γ X Z).map (splitObservation N n m u v)

theorem assemble_euclidean_split (hprojection : BridgeProjectionStatement)
    (hext : SplitMeasureExtStatement) (hfinite : SplitBridgeFiniteStatement)
    (hfd : SplitFiniteDimensionalStatement) : EuclideanBridgeSplitStatement := by
  intro N β γ X Z
  obtain ⟨hleft, hright⟩ := hfinite N β γ X Z
  exact hext N _ _ hleft hright (hfd hprojection N β γ X Z)

end SFLean.Full.Defs.Paths
