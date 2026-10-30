module

public import SFLean.Full.Thermal.Slab.Laws
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

@[expose] public section

/-! Proposition 5.1 and the ordinary-slab transfer, with explicit heat-kernel jobs. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Thermal.Slab
open SFLean.Full.Defs.Paths

def PositivePartitionStatement (q : Parameters) : Prop :=
  0 < partition q ∧ partition q < ⊤
def KernelMeasurableStatement (g : Geometry) : Prop :=
  IsOpen (physicalRegion g) → ∀ N r u, 0 < r → 0 < u →
    Measurable (fun z : Start N × Start N => symmetricKernel g N r u z.1 z.2)
def KernelSymmetryStatement (g : Geometry) : Prop :=
  IsOpen (physicalRegion g) → ∀ N r u X Y, 0 < r → 0 < u →
    symmetricKernel g N r u X Y = symmetricKernel g N r u Y X
def KernelPermutationStatement (g : Geometry) : Prop :=
  IsOpen (physicalRegion g) → ∀ N r u X Y (pi : Equiv.Perm (Fin N)), 0 < r → 0 < u →
    symmetricKernel g N r u X (fun i => Y (pi i)) = symmetricKernel g N r u X Y
def SymmetricSemigroupStatement (g : Geometry) : Prop :=
  IsOpen (physicalRegion g) → ∀ N r u v X Z, 0 < r → 0 < u → 0 < v →
    (∫⁻ Y, symmetricKernel g N r u X Y * symmetricKernel g N r v Y Z
      ∂positionLaw g N) = symmetricKernel g N r (u+v) X Z
def FreeDisintegrationStatement (g : Geometry) : Prop :=
  ∀ N u, 0 < u → Measurable (fun x : Path N => x zeroTime) ∧
    Measurable (fun x : Path N => x oneTime) ∧
    Measurable (fun p : Start N × Start N => freeBridge g N u p.1 p.2) ∧
    ∀ X Y, (freeBridge g N u X Y)
      {x | x zeroTime = X ∧ configurationAt g x oneTime = (fun i => canonical g (Y i))} =
        freeBridge g N u X Y univ
def KilledSplitStatement (q : Parameters) : Prop :=
  ∀ u : Time, ((commonPaths q).map (fun x => configurationAt q.geometry x u)) = equilibrium q
def SlabMassStatement (q : Parameters) : Prop := (commonPaths q) univ = 1
def PurifiedMarginalStatement (q : Parameters) : Prop := purifiedPaths q = commonPaths q
def OrdinaryMarginalStatement (q : Parameters) : Prop := oneSlabPaths q = commonPaths q

/-- Semigroup and Tonelli job for the normalization, before any Gibbs use. -/
def SlabNormalizationFromKernelsStatement (q : Parameters) : Prop :=
  basicRanges q → PositivePartitionStatement q → KernelMeasurableStatement q.geometry →
  SymmetricSemigroupStatement q.geometry → SlabMassStatement q
def PurifiedConvolutionStatement (q : Parameters) : Prop :=
  basicRanges q → PositivePartitionStatement q → KernelMeasurableStatement q.geometry →
  KernelSymmetryStatement q.geometry → SymmetricSemigroupStatement q.geometry →
  PurifiedMarginalStatement q
def SlotRelabelingStatement (q : Parameters) : Prop :=
  basicRanges q → PositivePartitionStatement q → KernelMeasurableStatement q.geometry →
  KernelPermutationStatement q.geometry → FreeDisintegrationStatement q.geometry →
  OrdinaryMarginalStatement q
def StationarityFromSplitStatement (q : Parameters) : Prop :=
  basicRanges q → PositivePartitionStatement q → KernelMeasurableStatement q.geometry →
  SymmetricSemigroupStatement q.geometry → KilledSplitStatement q

def squareRootKernel (q : Parameters) (X W : Start q.N) : ℝ≥0∞ :=
  (partition q)^(-(1/2) : ℝ) *
    symmetricKernel q.geometry q.N (radius q) (beta q/2) X W
def midpointDensity (q : Parameters) : Measure (Start q.N × Start q.N) :=
  ((positionLaw q.geometry q.N).prod (positionLaw q.geometry q.N)).withDensity
    fun z => (squareRootKernel q z.1 z.2)^2
def MidpointSquareStatement (q : Parameters) : Prop :=
  (purified q).map (fun z => (configurationAt q.geometry z.1 (clampTime (1/2)), z.2)) =
    midpointDensity q
def SquareRootNormalizationStatement (q : Parameters) : Prop :=
  (∫⁻ z, (squareRootKernel q z.1 z.2)^2
    ∂((positionLaw q.geometry q.N).prod (positionLaw q.geometry q.N))) = 1
def SquareRootFactorizationStatement (q : Parameters) : Prop :=
  ∀ X Y, (∫⁻ W, squareRootKernel q X W * squareRootKernel q Y W
    ∂positionLaw q.geometry q.N) =
    (partition q)⁻¹*symmetricKernel q.geometry q.N (radius q) (beta q) X Y

def PurificationStatement (q : Parameters) : Prop :=
  IsProbabilityMeasure (commonPaths q) ∧
  PurifiedMarginalStatement q ∧ OrdinaryMarginalStatement q ∧
  (∀ u : Time, (purifiedPaths q).map (fun x => configurationAt q.geometry x u) = equilibrium q) ∧
  MidpointSquareStatement q ∧ SquareRootNormalizationStatement q ∧
  SquareRootFactorizationStatement q

theorem purification_assembly (q : Parameters) (hmass : SlabMassStatement q)
    (hpur : PurifiedMarginalStatement q) (hord : OrdinaryMarginalStatement q)
    (hstationary : KilledSplitStatement q) (hmid : MidpointSquareStatement q)
    (hnorm : SquareRootNormalizationStatement q) (hfactor : SquareRootFactorizationStatement q) :
    PurificationStatement q := by
  refine ⟨⟨hmass⟩, hpur, hord, ?_, hmid, hnorm, hfactor⟩
  intro u
  rw [hpur]
  exact hstationary u

theorem transfer_jointBound (s : Spatial) (q : Parameters) (H p depth : ℝ)
    (hpur : PurifiedMarginalStatement q) (hord : OrdinaryMarginalStatement q)
    (h : jointBound s q H p depth (purifiedPaths q)) :
    jointBound s q H p depth (oneSlabPaths q) := by
  rw [hord, ← hpur]
  exact h

theorem purification_from_kernels (q : Parameters) (hq : basicRanges q)
    (hZ : PositivePartitionStatement q) (hm : KernelMeasurableStatement q.geometry)
    (hs : KernelSymmetryStatement q.geometry) (hp : KernelPermutationStatement q.geometry)
    (hc : SymmetricSemigroupStatement q.geometry) (hf : FreeDisintegrationStatement q.geometry)
    (hn : SlabNormalizationFromKernelsStatement q) (hpur : PurifiedConvolutionStatement q)
    (hslots : SlotRelabelingStatement q) (hstationary : StationarityFromSplitStatement q)
    (hmid : MidpointSquareStatement q) (hsquare : SquareRootNormalizationStatement q)
    (hfactor : SquareRootFactorizationStatement q) : PurificationStatement q := by
  exact purification_assembly q (hn hq hZ hm hc) (hpur hq hZ hm hs hc)
    (hslots hq hZ hm hp hf) (hstationary hq hZ hm hc) hmid hsquare hfactor

end SFLean.Full.Thermal.Slab
