module

public import SFLean.Full.Slabs.Observables
public import SFLean.Full.Slabs.Refinements
public import SFLean.Full.Defs.Paths.AreaNodes

@[expose] public section

/-! Second split of arbitrary-cut additivity for the fixed Borel area version.
The comparison concerns two deterministic meshes under an actual free bridge.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.Slabs
open SFLean.Full.Defs.Paths

def vectorLeftSum (N m : ℕ) (x₀ : R3) (x : ContainerPath N) : R3 :=
  ∑ i, singleLeftSum m x₀ (containerParticlePath N x i)
def vectorArea (N : ℕ) (x₀ : R3) (x : ContainerPath N) : R3 :=
  ∑ i, singleArea x₀ (containerParticlePath N x i)
def prefixPath (N : ℕ) (s t : Duration) (x : ContainerPath N) : ContainerPath N :=
  (splitEuclidean N s t x).2.1
def suffixPath (N : ℕ) (s t : Duration) (x : ContainerPath N) : ContainerPath N :=
  (splitEuclidean N s t x).2.2

def AreaMeshComparisonStatement : Prop :=
  ∀ (N : ℕ) (s t : Duration) (Y Z : Start N) (x₀ : R3),
    Tendsto (fun m => eLpNorm (fun x => vectorLeftSum N m x₀ x -
      vectorLeftSum N m x₀ (prefixPath N s t x) -
      vectorLeftSum N m x₀ (suffixPath N s t x)) 2
        (euclideanBridge N (addDuration s t) Y Z)) atTop (𝓝 0)
def AreaSplitLimitsStatement : Prop :=
  AreaConvergenceStatement → EuclideanBridgeSplitStatement →
  ∀ (N : ℕ) (s t : Duration) (Y Z : Start N) (x₀ : R3),
    ∀ᵐ x ∂euclideanBridge N (addDuration s t) Y Z,
      Tendsto (fun m => vectorLeftSum N m x₀ x) atTop (𝓝 (vectorArea N x₀ x)) ∧
      Tendsto (fun m => vectorLeftSum N m x₀ (prefixPath N s t x)) atTop
        (𝓝 (vectorArea N x₀ (prefixPath N s t x))) ∧
      Tendsto (fun m => vectorLeftSum N m x₀ (suffixPath N s t x)) atTop
        (𝓝 (vectorArea N x₀ (suffixPath N s t x)))
def AreaBridgeAdditivityStatement : Prop :=
  ∀ (N : ℕ) (s t : Duration) (Y Z : Start N) (x₀ : R3),
    ∀ᵐ x ∂euclideanBridge N (addDuration s t) Y Z,
      vectorArea N x₀ x = vectorArea N x₀ (prefixPath N s t x) +
        vectorArea N x₀ (suffixPath N s t x)
def AreaBridgeNodeStatement : Prop :=
  AreaConvergenceStatement → EuclideanBridgeSplitStatement →
    AreaMeshComparisonStatement → AreaSplitLimitsStatement → AreaBridgeAdditivityStatement

def FullObservableMomentsStatement : Prop := Physical fun _ _ _ _ G =>
  ∀ β : Duration, MemLp G.piece 2 (G.law β)
def ComplementBoundStatement : Prop := Physical fun _ _ _ _ G =>
  ∀ s : Duration, ∃ C : NNReal, ∀ Y Z,
    Y ∈ G.configurations → Z ∈ G.configurations → kernelMass G s (Y,Z) ≤ C
def RawPieceMomentStatement : Prop := Physical fun _ _ _ _ G =>
  ∀ s : Duration, ∃ C : NNReal, ∀ Y Z,
    Y ∈ G.configurations → Z ∈ G.configurations →
    (∫⁻ d, ENNReal.ofReal (‖G.piece d‖ ^ 2) ∂rawSlab G s (Y,Z)) ≤ C
def PieceMomentNodeStatement : Prop :=
  ScheduleStatement → NormalizerStatement → CatLawStatement → EverySlabMarginalStatement →
    FullObservableMomentsStatement → ComplementBoundStatement → RawPieceMomentStatement → PieceMomentsStatement
def PieceAdditivityNodeStatement : Prop :=
  ScheduleStatement → CatGluingStatement → EndpointSupportStatement →
    LiftExistsStatement → LiftDisplacementUniqueStatement →
    AreaBridgeAdditivityStatement → PieceAdditivityStatement
def ScalarMomentNodeStatement : Prop := PieceMomentsStatement → ScalarMomentsStatement
def CoordinateNodeStatement : Prop := PieceMeasurableStatement → CoordinateMeasurableStatement

end SFLean.Full.Slabs
