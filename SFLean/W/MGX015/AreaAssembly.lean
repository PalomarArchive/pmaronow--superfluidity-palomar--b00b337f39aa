module

public import SFLean.Full.Area.GaussianAssembly
public import SFLean.Full.Defs.Paths.OAIBridge
public import SFLean.W.ARW001.PolygonRotation
public import SFLean.W.ARW002.DyadicTransform
public import SFLean.W.ARW003.LimitTransforms
public import SFLean.W.ARW004.Polygon
public import SFLean.W.ARW005.ConvergenceTransforms
public import SFLean.W.ARW019.PartitionEnergy
public import SFLean.W.ARW020.PartitionComparison
public import SFLean.W.ARW021.SegmentWiener
public import SFLean.W.ARW022.WienerCutConvergence
public import SFLean.W.ARW023.Additivity
public import SFLean.W.ARW031.Partition
public import SFLean.W.ARW046.SeriesGrid
public import SFLean.W.ARW047.SeriesMidpoint
public import SFLean.W.ARW048.CoefficientBlocks
public import SFLean.W.ARW049.ChordMoments
public import SFLean.W.ARW050.IncrementMoments
public import SFLean.W.ARW052.SummableIncrements
public import SFLean.W.ARW053.Summation
public import SFLean.W.ARW055.Coarse
public import SFLean.W.ARW055.Increment
public import SFLean.W.PATH007.AreaBorel
public import SFLean.W.PATH007.AreaIncrement

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX015
open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem algebra_package : SFLean.Full.Area.AlgebraPackageStatement :=
  assemble_algebra ARW004.PolygonReferenceStatement_holds dyadic_polygon
    ARW004.PolygonSimilarityStatement_holds ARW001.PolygonRotationStatement_holds
    ARW004.PolygonReversalStatement_holds ARW002.DyadicTransformStatement_holds
    ARW003.LimitTransformsStatement_holds ARW005.ConvergenceTransformsStatement_holds

theorem wiener_convergence : SFLean.Full.Area.WienerConvergenceStatement := by
  have hD := ARW050.IncrementMomentsStatement_holds
    ARW048.CoefficientBlocksStatement_holds ARW055.CoarseChordStatement_holds
    ARW046.SeriesGridStatement_holds ARW055.SeriesIncrementStatement_holds
    ARW047.SeriesMidpointStatement_holds OAIBridge.gaussian_series
    PATH007.AreaIncrementIdentityStatement_holds ARW049.WienerChordMomentsStatement_holds
  have hnorm := increment_norms_of_moments hD
  exact ARW053.SummationLimitStatement_holds PATH007.AreaBorelStatement_holds
    (dyadic_reference ARW004.PolygonReferenceStatement_holds dyadic_polygon)
    OAIBridge.gaussian_series hnorm (ARW052.SummableIncrementNormsStatement_holds hnorm)

theorem partition_independence : SFLean.Full.Area.PartitionIndependenceStatement :=
  ARW020.PartitionComparisonStatement_holds ARW019.PartitionRefinementEnergyStatement_holds
    ARW031.PartitionMergeStatement_holds wiener_convergence dyadic_polygon

theorem wiener_partition_additivity (n : ℕ) (p : Fin (n+1) → Time)
    (hp : validPartition p) :
    ∀ᵐ w ∂wiener3, ∀ a : R3, singleArea a w = pieceArea p a w :=
  ARW023.WienerAdditivityStatement_holds partition_independence
    ARW022.WienerCutConvergenceStatement_holds algebra_package wiener_convergence
    ARW021.SegmentWienerLawStatement_holds ARW004.PolygonConcatenationStatement_holds n p hp

end SFLean.Full.W.MGX015
