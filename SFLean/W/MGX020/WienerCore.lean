module

public import SFLean.Full.Area.GaussianAssembly
public import SFLean.Full.Defs.Paths.OAIBridge
public import SFLean.W.ARW004.Polygon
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

open MeasureTheory Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX020

open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem increment_moments :
    ∀ m : ℕ, MemLp (fun ξ => areaIncrement m 0 (seriesPath ξ)) 2 noise3Law ∧
      (∫ ξ, areaIncrement m 0 (seriesPath ξ) ∂noise3Law) = 0 ∧
      ∀ i j : Fin 3,
        (∫ ξ, areaIncrement m 0 (seriesPath ξ) i * areaIncrement m 0 (seriesPath ξ) j
          ∂noise3Law) = (1/8 : ℝ)*(1/2 : ℝ)^m*delta i j :=
  ARW050.IncrementMomentsStatement_holds
    ARW048.CoefficientBlocksStatement_holds ARW055.CoarseChordStatement_holds
    ARW046.SeriesGridStatement_holds ARW055.SeriesIncrementStatement_holds
    ARW047.SeriesMidpointStatement_holds OAIBridge.gaussian_series
    PATH007.AreaIncrementIdentityStatement_holds ARW049.WienerChordMomentsStatement_holds

theorem wiener_convergence : WienerConvergenceStatement := by
  have hnorm := increment_norms_of_moments increment_moments
  exact ARW053.SummationLimitStatement_holds PATH007.AreaBorelStatement_holds
    (dyadic_reference ARW004.PolygonReferenceStatement_holds dyadic_polygon)
    OAIBridge.gaussian_series hnorm (ARW052.SummableIncrementNormsStatement_holds hnorm)

end SFLean.Full.W.MGX020
