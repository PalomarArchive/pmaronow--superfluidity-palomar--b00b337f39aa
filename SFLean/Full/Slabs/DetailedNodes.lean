module

public import SFLean.Full.Slabs.Foundations
public import SFLean.Full.Slabs.AreaRefinements

@[expose] public section

/-! Further leaves for trace normalization, arbitrary meshes, and the
Lebesgue-initial Brownian process used in the purified law.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.Slabs
open SFLean.Full.Defs.Paths

def RawLoopFormulaStatement : Prop :=
  (∀ (N : ℕ) (L : Length) (a : ℝ), TorusStanding N L a → ∀ β : Duration,
    rawBose N L a β = (cutMeasure (torusGas N L a)).bind
      (fun Y => rawSlab (torusGas N L a) β (Y,Y))) ∧
  (∀ (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3), ContainerStanding N L a Ω →
    ∀ (x₀ : R3) (β : Duration), rawContainerBose N L a Ω β =
      (cutMeasure (containerGas N L a Ω x₀)).bind
        (fun Y => rawSlab (containerGas N L a Ω x₀) β (Y,Y)))
def RawLoopNodeStatement : Prop :=
  EuclideanEndpointStatement → BridgeRepresentativeStatement →
    RawSlabMeasurableStatement → RawLoopFormulaStatement
def TraceAndBoseNodeStatement : Prop :=
  RawLoopFormulaStatement → RawSlabMeasurableStatement →
    DiagonalTraceStatement ∧ BoseBridgeFormulaStatement
def FreeBinaryNodeStatement : Prop :=
  EuclideanBridgeSplitStatement → BridgeRepresentativeStatement →
    BridgeFamilyMeasurableStatement → BinaryCatMeasurableStatement → FreeBinaryBridgeStatement
def KernelCompositionNodeStatement : Prop :=
  RawSlabMeasurableStatement → RawSlabFiniteStatement → BinaryCatMeasurableStatement →
    TwoSlabLawStatement → KernelCompositionStatement
def PieceMeasurableNodeStatement : Prop :=
  LiftDisplacementMeasurableStatement → AreaBorelStatement → PieceMeasurableStatement

def AreaMeshErrorBoundStatement : Prop :=
  ∀ (N : ℕ) (s t : Duration) (Y Z : Start N) (x₀ : R3),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      (∫⁻ x, ENNReal.ofReal (‖vectorLeftSum N m x₀ x -
        vectorLeftSum N m x₀ (prefixPath N s t x) -
        vectorLeftSum N m x₀ (suffixPath N s t x)‖ ^ 2)
          ∂euclideanBridge N (addDuration s t) Y Z) ≤ ENNReal.ofReal (C * (1/2 : ℝ)^m)
def AreaMeshComparisonNodeStatement : Prop := AreaMeshErrorBoundStatement → AreaMeshComparisonStatement

def gapDuration {n : ℕ} (δ : Duration) (u : Fin (n+1) → Time) (j : Fin n) : Duration :=
  if h : (u j.castSucc).val < (u j.succ).val then
    ⟨δ.val * ((u j.succ).val - (u j.castSucc).val), mul_pos δ.property (sub_pos.mpr h)⟩ else δ
def FreePathFiniteDimensionalStatement : Prop := Physical fun N X _ _ G =>
  ∀ (δ : Duration) (n : ℕ) (u : Fin (n+1) → Time), StrictMono u →
    (freePathLaw G δ).map (fun x => fun j => x (u j)) =
      (Measure.pi (fun _ : Fin (n+1) => G.spatial)).withDensity
        (fun Y => ∏ j : Fin n, G.bridge (gapDuration δ u j) (Y j.castSucc) (Y j.succ) univ)

end SFLean.Full.Slabs
