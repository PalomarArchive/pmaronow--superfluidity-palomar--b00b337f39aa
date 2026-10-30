module

public import SFLean.Full.Winding.ScalingEasy
public import SFLean.Full.Winding.Challenge
public import SFLean.Full.Defs.Paths.OAIBridge
public import SFLean.Full.Defs.Paths.SplitNodes
public import SFLean.Full.Defs.Paths.SupportNodes

@[expose] public section

/-! One entry point from the remaining leaves to every assigned winding target.
Proved elementary leaves and OAI correspondence results are supplied here.
-/
noncomputable section
namespace SFLean.Full.Winding
open SFLean.Full.Defs.Paths

def WindingPackageStatement : Prop :=
  ThmIdSubgaussianStatement ∧ ThmMainWindingStatement ∧ CorIdTailsStatement ∧
    CorIdScalingStatement ∧ CorMainWindingScalingUpperStatement

theorem assemble_package
    (hgauss : GaussianLatticeBoundStatement) (hdom : DomainMeasurableStatement)
    (htailSeries : SeriesTailControlStatement) (hhead : SeriesHeadSmallStatement)
    (hindep : SeriesHeadTailIndependentStatement) (hball : SeriesSmallBallStatement)
    (hfinite : NormalizerFiniteStatement)
    (hpositive : NormalizerPositiveStatement) (hjoint : EuclideanKernelMeasurableStatement)
    (hrep : BridgeRepresentativeStatement) (hsplitExt : SplitMeasureExtStatement)
    (hsplitFinite : SplitBridgeFiniteStatement) (hsplitFD : SplitFiniteDimensionalStatement)
    (hkilled : TorusKilledSplitStatement) (hsymm : TorusKilledSymmetryStatement)
    (hboson : SymmetrizedKernelSplitStatement) (htrans : KernelTranslationStatement)
    (hdiag : PartitionDiagonalStatement) (hfactor : OverlapFactorizationStatement)
    (hhaar : TranslationPreservingStatement) (hborel : KernelBorelStatement)
    (hcs : OverlapCauchyStatement) (hperiod : OverlapLatticeStatement)
    (hdyadic : DyadicDisplacementMeasurableStatement) (hstabilize : LiftDyadicStabilizationStatement)
    (hsector : WindingSectorStatement) (hweighted : WeightedShearStatement)
    (hsectorShear : SectorShearStatement) (hraw : RawLaplaceStatement)
    (hsignedBridge : SignedBridgeStatement) (hsignedRaw : SignedRawLawStatement)
    (hsignedW : WindingSignedStatement) (hsignedLaw : SignedWindingLawStatement)
    (hsignedMom : SymmetryMomentsStatement) (hsecond : DirectionalSecondMomentStatement)
    (hscaledFinite : FiniteScalingStatement) (htransport : ScaledLawTransportStatement)
    (hscaledLaplace : ScaledLaplaceLawStatement) (htight : TightnessFromMomentsStatement)
    (hweak : WeakLaplaceStatement) (hweakSymm : WeakSymmetryStatement)
    (hcompact : CompactScalingStatement) (hlower : ScaledLowerTailStatement)
    (hweakMom : WeakMomentTransportStatement) (hcov : ScaledLimitCovarianceStatement) :
    WindingPackageStatement := by
  have hsmall := assemble_small_ball OAIBridge.gaussian_series htailSeries hhead hindep hball
  have hsplit := assemble_euclidean_split OAIBridge.bridge_projection hsplitExt hsplitFinite hsplitFD
  have hdisp := assemble_displacement_measurable hdyadic hstabilize
  have hmain := assemble_subgaussian hgauss OAIBridge.euclidean_endpoint hdom hsmall
    hfinite hpositive hjoint hrep hsplit hkilled hsymm hboson htrans hdiag hfactor hhaar
    hborel hcs hperiod lift_exists lift_displacement_unique hdisp winding_measurable hsector
    normalized_shear gaussian_square hweighted shear_survival hsectorShear hraw laplace_normalize
    lattice_shear hsignedBridge hsignedRaw hsignedW hsignedLaw hsignedMom
  have htail := assemble_tails hmain hsecond
  exact ⟨hmain, assemble_main_winding hmain, htail,
    assemble_scaling hmain htail hscaledFinite htransport hscaledLaplace generic_radial_moment htight
      hweak hweakSymm hcompact hlower hweakMom hcov, printed_upper_from_main hmain⟩

end SFLean.Full.Winding
