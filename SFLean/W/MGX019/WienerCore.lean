module

public import SFLean.Full.Area.GaussianAssembly
public import SFLean.Full.Defs.Paths.OAIBridge
public import SFLean.W.PATH007.AreaBorel
public import SFLean.W.PATH007.AreaIncrement
public import SFLean.W.ARW004.Polygon
public import SFLean.W.ARW001.PolygonRotation
public import SFLean.W.ARW002.DyadicTransform
public import SFLean.W.ARW003.LimitTransforms
public import SFLean.W.ARW005.ConvergenceTransforms
public import SFLean.W.ARW043.FiniteMoments
public import SFLean.W.ARW044.LimitMoments
public import SFLean.W.ARW045.TailEnergy
public import SFLean.W.ARW046.SeriesGrid
public import SFLean.W.ARW047.SeriesMidpoint
public import SFLean.W.ARW048.CoefficientBlocks
public import SFLean.W.ARW049.ChordMoments
public import SFLean.W.ARW050.IncrementMoments
public import SFLean.W.ARW051.HeadOrthogonality
public import SFLean.W.ARW052.SummableIncrements
public import SFLean.W.ARW053.Summation
public import SFLean.W.ARW054.Endpoint
public import SFLean.W.ARW055.Orthogonality

@[expose] public section

noncomputable section

namespace SFLean.Full.W.MGX019

open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem wiener_core : WienerCoreStatement :=
  assemble_wiener OAIBridge.gaussian_series
    SFLean.Full.W.PATH007.AreaBorelStatement_holds
    SFLean.Full.W.PATH007.AreaIncrementIdentityStatement_holds
    SFLean.Full.W.ARW004.PolygonReferenceStatement_holds
    SFLean.Full.W.ARW046.SeriesGridStatement_holds
    SFLean.Full.W.ARW047.SeriesMidpointStatement_holds
    SFLean.Full.W.ARW055.CoarseChordStatement_holds
    SFLean.Full.W.ARW048.CoefficientBlocksStatement_holds
    SFLean.Full.W.ARW055.SeriesIncrementStatement_holds
    SFLean.Full.W.ARW049.WienerChordMomentsStatement_holds
    SFLean.Full.W.ARW050.IncrementMomentsStatement_holds
    SFLean.Full.W.ARW051.IncrementHeadOrthogonalityStatement_holds
    SFLean.Full.W.ARW055.IncrementOrthogonalityStatement_holds
    SFLean.Full.W.ARW052.SummableIncrementNormsStatement_holds
    SFLean.Full.W.ARW053.SummationLimitStatement_holds
    (wiener_moment_pass
      SFLean.Full.W.ARW043.WienerFiniteMomentPassStatement_holds
      SFLean.Full.W.ARW044.WienerLimitMeanCovarianceStatement_holds
      SFLean.Full.W.ARW045.WienerLimitTailEnergyStatement_holds)
    SFLean.Full.W.ARW054.WienerEndpointOrthogonalityStatement_holds

theorem area_algebra : AlgebraPackageStatement :=
  assemble_algebra SFLean.Full.W.ARW004.PolygonReferenceStatement_holds dyadic_polygon
    SFLean.Full.W.ARW004.PolygonSimilarityStatement_holds
    SFLean.Full.W.ARW001.PolygonRotationStatement_holds
    SFLean.Full.W.ARW004.PolygonReversalStatement_holds
    SFLean.Full.W.ARW002.DyadicTransformStatement_holds
    SFLean.Full.W.ARW003.LimitTransformsStatement_holds
    SFLean.Full.W.ARW005.ConvergenceTransformsStatement_holds

end SFLean.Full.W.MGX019
