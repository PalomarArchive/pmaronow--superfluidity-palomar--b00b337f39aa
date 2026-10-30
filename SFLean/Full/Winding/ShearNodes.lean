module

public import SFLean.Full.Winding.KernelNodes
public import Mathlib.Tactic.GCongr

@[expose] public section

/-! Two further splits of the exact shear identity: deterministic bridge transport,
then one lift sector, then Tonelli over sectors and permutations.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SFLean.Full.Winding
open SFLean.Full.Defs.Paths

def shearEuclidean (N : ℕ) (v : R3) (x : ContainerPath N) : ContainerPath N :=
  ⟨fun t i => x t i - t.val • v, by fun_prop⟩
def shearTorus (N : ℕ) (L : Length) (v : R3) (x : ConfigurationPath N L) :
    ConfigurationPath N L :=
  ⟨fun t i c => x t i c - ((t.val * v c : ℝ) : AddCircle L.val), by fun_prop⟩
def shearWeight (N : ℕ) (L : Length) (X Y : Start N) (t : R3) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (∑ i, inner ℝ t (Y i - X i) / L.val))
def NormalizedShearStatement : Prop :=
  ∀ (N : ℕ) (β : Duration) (X Y : Start N) (v : R3),
    (normalizedEuclideanBridge N β X Y).map (shearEuclidean N v) =
      normalizedEuclideanBridge N β X (fun i => Y i - v)
def GaussianSquareStatement : Prop :=
  ∀ (L : Length) (β : Duration) (t d : R3),
    heatDensity β d * Real.exp (inner ℝ t d / L.val) =
      Real.exp (β.val * ‖t‖ ^ 2 / L.val ^ 2) * heatDensity β (d - shearVector L β t)
def WeightedShearStatement : Prop :=
  NormalizedShearStatement → GaussianSquareStatement →
  ∀ (N : ℕ) (L : Length) (β : Duration) (X Y : Start N) (t : R3),
    ((shearWeight N L X Y t) • euclideanBridge N β X Y).map
      (shearEuclidean N (shearVector L β t)) =
        gaussianBound N L β t • euclideanBridge N β X (fun i => Y i - shearVector L β t)
def ShearSurvivalStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (v : R3) (x : ConfigurationPath N L),
    shearTorus N L v x ∈ survives N L a ↔ x ∈ survives N L a
def SectorShearStatement : Prop :=
  LiftExistsStatement → LiftDisplacementUniqueStatement → EuclideanEndpointStatement →
  WindingSectorStatement → NormalizedShearStatement → GaussianSquareStatement →
  WeightedShearStatement → ShearSurvivalStatement → DomainMeasurableStatement →
  ∀ (N : ℕ) (L : Length) (a : ℝ) (β : Duration) (π : Equiv.Perm (Fin N))
    (X : Start N) (k : Sector N) (t : R3),
    (∫⁻ _x in survives N L a,
      ENNReal.ofReal (Real.exp (inner ℝ t (∑ i, integerVector (k i))))
      ∂(euclideanBridge N β X (liftedEndpoint N L (fun i => X (π i)) k)).map
        (projectedPath N L)) =
      gaussianBound N L β t *
        ((euclideanBridge N β X
          (fun i => liftedEndpoint N L (fun i => X (π i)) k i - shearVector L β t)).map
          (projectedPath N L)) (survives N L a)
def RawLaplaceStatement : Prop :=
  LiftExistsStatement → LiftDisplacementUniqueStatement → EuclideanEndpointStatement →
  WindingSectorStatement → NormalizedShearStatement → GaussianSquareStatement →
  WeightedShearStatement → ShearSurvivalStatement → SectorShearStatement →
  EuclideanKernelMeasurableStatement → BridgeRepresentativeStatement →
  DomainMeasurableStatement → LiftDisplacementMeasurableStatement → WindingMeasurableStatement →
  ∀ (N : ℕ) (L : Length) (a : ℝ) (β : Duration) (t : R3),
    laplace (rawBose N L a β) (winding N L) t =
      gaussianBound N L β t * overlap N L a β (shearVector L β t)
def LaplaceNormalizeStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (β : Duration) (t : R3),
    laplace (bose N L a β) (winding N L) t =
      laplace (rawBose N L a β) (winding N L) t / partition N L a β
def LatticeShearStatement : Prop :=
  ∀ (L : Length) (β : Duration) (t : R3),
    equalityLattice L β t → latticeShift L (shearVector L β t)

/-- Multiplying and dividing by the same finite nonzero mass is legitimate. -/
theorem laplace_of_overlap (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (hzero : partition N L a β ≠ 0) (hfinite : partition N L a β ≠ ⊤)
    (hover : OverlapConclusion N L a β)
    (hidentity : ∀ t : R3, laplace (bose N L a β) (winding N L) t =
      gaussianBound N L β t * overlap N L a β (shearVector L β t) / partition N L a β)
    (hlattice : LatticeShearStatement) : LaplaceConclusion N L a β := by
  intro t
  have hbound : laplace (bose N L a β) (winding N L) t ≤ gaussianBound N L β t := by
    rw [hidentity t]
    calc
      _ ≤ gaussianBound N L β t * partition N L a β / partition N L a β :=
        by gcongr; exact (hover.1 _).2
      _ = gaussianBound N L β t := ENNReal.mul_div_cancel_right hzero hfinite
  refine ⟨hbound.trans_lt ENNReal.ofReal_lt_top, hidentity t, hbound, ?_⟩
  intro ht
  rw [hidentity t, hover.2.2 _ (hlattice L β t ht)]
  exact ENNReal.mul_div_cancel_right hzero hfinite

end SFLean.Full.Winding
