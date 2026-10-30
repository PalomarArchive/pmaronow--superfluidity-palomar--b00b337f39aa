module

public import SFLean.Full.Fix2.THM2.Physical

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Fix2.THM2
open SFLean.Full.Thermal.Slab SFLean.Full.Defs.Paths

def KilledSplitStatementV2 (q : Parameters) : Prop :=
  basicRanges q → PositivePartitionStatement q → KilledSplitStatement q
def SlabMassStatementV2 (q : Parameters) : Prop :=
  basicRanges q → PositivePartitionStatement q → SlabMassStatement q
def PurifiedMarginalStatementV2 (q : Parameters) : Prop :=
  basicRanges q → PositivePartitionStatement q → PurifiedMarginalStatement q
def MidpointSquareStatementV2 (q : Parameters) : Prop :=
  basicRanges q → PositivePartitionStatement q → MidpointSquareStatement q
def SquareRootNormalizationStatementV2 (q : Parameters) : Prop :=
  basicRanges q → PositivePartitionStatement q → SquareRootNormalizationStatement q
def SquareRootFactorizationStatementV2 (q : Parameters) : Prop :=
  basicRanges q → PositivePartitionStatement q → SquareRootFactorizationStatement q

theorem killedSplit_from_kernelsV2 (q : Parameters)
    (hm : KernelMeasurableStatement q.geometry) (hc : SymmetricSemigroupStatement q.geometry)
    (h : StationarityFromSplitStatement q) : KilledSplitStatementV2 q :=
  fun hq hZ => h hq hZ hm hc

theorem slabMass_from_kernelsV2 (q : Parameters)
    (hm : KernelMeasurableStatement q.geometry) (hc : SymmetricSemigroupStatement q.geometry)
    (h : SlabNormalizationFromKernelsStatement q) : SlabMassStatementV2 q :=
  fun hq hZ => h hq hZ hm hc

theorem purifiedMarginal_from_kernelsV2 (q : Parameters)
    (hm : KernelMeasurableStatement q.geometry) (hs : KernelSymmetryStatement q.geometry)
    (hc : SymmetricSemigroupStatement q.geometry) (h : PurifiedConvolutionStatement q) :
    PurifiedMarginalStatementV2 q := fun hq hZ => h hq hZ hm hs hc

theorem purification_assemblyV2 (q : Parameters) (hq : basicRanges q)
    (hZ : PositivePartitionStatement q) (hmass : SlabMassStatementV2 q)
    (hpur : PurifiedMarginalStatementV2 q) (hord : OrdinaryMarginalStatement q)
    (hstationary : KilledSplitStatementV2 q) (hmid : MidpointSquareStatementV2 q)
    (hnorm : SquareRootNormalizationStatementV2 q) (hfactor : SquareRootFactorizationStatementV2 q) :
    PurificationStatement q :=
  purification_assembly q (hmass hq hZ) (hpur hq hZ) hord
    (hstationary hq hZ) (hmid hq hZ) (hnorm hq hZ) (hfactor hq hZ)

theorem transfer_jointBoundV2 (s : Spatial) (q : Parameters) (H p depth : ℝ)
    (hq : basicRanges q) (hZ : PositivePartitionStatement q)
    (hpur : PurifiedMarginalStatementV2 q) (hord : OrdinaryMarginalStatement q)
    (h : jointBound s q H p depth (purifiedPaths q)) :
    jointBound s q H p depth (oneSlabPaths q) :=
  transfer_jointBound s q H p depth (hpur hq hZ) hord h

theorem purification_from_kernelsV2 (q : Parameters) (hq : basicRanges q)
    (hZ : PositivePartitionStatement q) (hm : KernelMeasurableStatement q.geometry)
    (hs : KernelSymmetryStatement q.geometry) (hp : KernelPermutationStatement q.geometry)
    (hc : SymmetricSemigroupStatement q.geometry) (hf : FreeDisintegrationStatement q.geometry)
    (hn : SlabNormalizationFromKernelsStatement q) (hpur : PurifiedConvolutionStatement q)
    (hslots : SlotRelabelingStatement q) (hstationary : StationarityFromSplitStatement q)
    (hmid : MidpointSquareStatementV2 q) (hnorm : SquareRootNormalizationStatementV2 q)
    (hfactor : SquareRootFactorizationStatementV2 q) : PurificationStatement q :=
  purification_assemblyV2 q hq hZ (slabMass_from_kernelsV2 q hm hc hn)
    (purifiedMarginal_from_kernelsV2 q hm hs hc hpur) (hslots hq hZ hm hp hf)
    (killedSplit_from_kernelsV2 q hm hc hstationary) hmid hnorm hfactor

theorem purifiedProbabilityV2 (q : Parameters) (hq : basicRanges q)
    (hZ : PositivePartitionStatement q) (hm : SlabMassStatementV2 q)
    (hp : PurifiedMarginalStatementV2 q) : IsProbabilityMeasure (purifiedPaths q) := by
  rw [hp hq hZ]
  exact ⟨hm hq hZ⟩

end SFLean.Full.Fix2.THM2
