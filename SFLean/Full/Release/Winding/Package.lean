module

public import SFLean.Full.Winding.Blueprint
public import SFLean.W.PATH008.KernelMeasurable
public import SFLean.W.PATH009.GaussianLattice
public import SFLean.W.PATH010.Representative
public import SFLean.W.PATH011.KilledSymmetry
public import SFLean.W.PATH012.Kernel
public import SFLean.W.PATH013.Domains
public import SFLean.W.PATH013.Winding
public import SFLean.W.PATH014.Dyadic
public import SFLean.W.PATH015.DyadicDisplacement
public import SFLean.W.PATH017.SplitMeasureExt
public import SFLean.W.PATH018.Split
public import SFLean.W.PATH019.Finite
public import SFLean.W.PATH020.HeadTail
public import SFLean.W.PATH021.SeriesSmallBall
public import SFLean.W.PATH022.Head
public import SFLean.W.PATH022.Tail
public import SFLean.W.PATH023.NormalizerPositive
public import SFLean.W.PATH024.Diagonal
public import SFLean.W.PATH024.Normalizer
public import SFLean.W.PATH024.Split
public import SFLean.W.PATH025.KernelBorel
public import SFLean.W.PATH026.Overlap
public import SFLean.W.PATH027.OverlapCauchy
public import SFLean.W.PATH028.Haar
public import SFLean.W.PATH028.Kernel
public import SFLean.W.PATH028.Lattice
public import SFLean.W.PATH029.SignedBridge
public import SFLean.W.PATH030.RawLaw
public import SFLean.W.PATH031.Moments
public import SFLean.W.PATH031.Signed
public import SFLean.W.PATH032.DirectionalSecondMoment
public import SFLean.W.PATH033.WeakLaplace
public import SFLean.W.PATH034.WeakMomentTransport
public import SFLean.W.PATH035.FiniteScaling
public import SFLean.W.PATH035.ScaledTransport
public import SFLean.W.PATH035.Tightness
public import SFLean.W.PATH035.WeakSymmetry
public import SFLean.W.PATH036.ScaledLimitCovariance
public import SFLean.W.PATH037.Scaling
public import SFLean.W.PATH038.SectorShear
public import SFLean.W.PATH039.RawLaplace
public import SFLean.W.PATH040.WeightedShear

@[expose] public section

/-! Closed winding package, with every blueprint node supplied by its proof. -/

namespace SFLean.Full.Release.Winding

open SFLean.Full.Winding

theorem package : WindingPackageStatement :=
  SFLean.Full.Winding.assemble_package
    SFLean.Full.W.PATH009.GaussianLatticeBoundStatement_holds
    SFLean.Full.W.PATH013.DomainMeasurableStatement_holds
    SFLean.Full.W.PATH022.SeriesTailControlStatement_holds
    SFLean.Full.W.PATH022.SeriesHeadSmallStatement_holds
    SFLean.Full.W.PATH020.SeriesHeadTailIndependentStatement_holds
    SFLean.Full.W.PATH021.SeriesSmallBallStatement_holds
    SFLean.Full.W.PATH024.NormalizerFiniteStatement_holds
    SFLean.Full.W.PATH023.NormalizerPositiveStatement_holds
    SFLean.Full.W.PATH008.EuclideanKernelMeasurableStatement_holds
    SFLean.Full.W.PATH010.BridgeRepresentativeStatement_holds
    SFLean.Full.W.PATH017.SplitMeasureExtStatement_holds
    SFLean.Full.W.PATH019.SplitBridgeFiniteStatement_holds
    SFLean.Full.W.PATH018.SplitFiniteDimensionalStatement_holds
    SFLean.Full.W.PATH012.TorusKilledSplitStatement_holds
    SFLean.Full.W.PATH011.TorusKilledSymmetryStatement_holds
    SFLean.Full.W.PATH024.SymmetrizedKernelSplitStatement_holds
    SFLean.Full.W.PATH028.KernelTranslationStatement_holds
    SFLean.Full.W.PATH024.PartitionDiagonalStatement_holds
    SFLean.Full.W.PATH026.OverlapFactorizationStatement_holds
    SFLean.Full.W.PATH028.TranslationPreservingStatement_holds
    SFLean.Full.W.PATH025.KernelBorelStatement_holds
    SFLean.Full.W.PATH027.OverlapCauchyStatement_holds
    SFLean.Full.W.PATH028.OverlapLatticeStatement_holds
    SFLean.Full.W.PATH015.DyadicDisplacementMeasurableStatement_holds
    SFLean.Full.W.PATH014.LiftDyadicStabilizationStatement_holds
    SFLean.Full.W.PATH013.WindingSectorStatement_holds
    SFLean.Full.W.PATH040.WeightedShearStatement_holds
    SFLean.Full.W.PATH038.SectorShearStatement_holds
    SFLean.Full.W.PATH039.RawLaplaceStatement_holds
    SFLean.Full.W.PATH029.SignedBridgeStatement_holds
    SFLean.Full.W.PATH030.SignedRawLawStatement_holds
    SFLean.Full.W.PATH031.WindingSignedStatement_holds
    SFLean.Full.W.PATH031.SignedWindingLawStatement_holds
    SFLean.Full.W.PATH031.SymmetryMomentsStatement_holds
    SFLean.Full.W.PATH032.DirectionalSecondMomentStatement_holds
    SFLean.Full.W.PATH035.FiniteScalingStatement_holds
    SFLean.Full.W.PATH035.ScaledLawTransportStatement_holds
    SFLean.Full.W.PATH037.ScaledLaplaceLawStatement_holds
    SFLean.Full.W.PATH035.TightnessFromMomentsStatement_holds
    SFLean.Full.W.PATH033.WeakLaplaceStatement_holds
    SFLean.Full.W.PATH035.WeakSymmetryStatement_holds
    SFLean.Full.W.PATH037.CompactScalingStatement_holds
    SFLean.Full.W.PATH037.ScaledLowerTailStatement_holds
    SFLean.Full.W.PATH034.WeakMomentTransportStatement_holds
    SFLean.Full.W.PATH036.ScaledLimitCovarianceStatement_holds

theorem thm_id_subgaussian : ThmIdSubgaussianStatement := package.1

theorem thm_main_winding : ThmMainWindingStatement := package.2.1

theorem cor_id_tails : CorIdTailsStatement := package.2.2.1

theorem cor_id_scaling : CorIdScalingStatement := package.2.2.2.1

theorem cor_main_winding_scaling_upper : CorMainWindingScalingUpperStatement :=
  package.2.2.2.2

theorem universal_scaling_upper : UniversalScalingUpperStatement :=
  upper_from_main thm_id_subgaussian

end SFLean.Full.Release.Winding
