module

public import SFLean.Full.Slabs.AreaRefinements
public import SFLean.Full.Winding.Easy
public import SFLean.W.PATH001.AreaMidpoint
public import SFLean.W.PATH002.AreaIncrementBound
public import SFLean.W.PATH003.AreaConvergence
public import SFLean.W.PATH004.EndpointBound
public import SFLean.W.PATH005.Normalizer
public import SFLean.W.PATH006.ContainerArea
public import SFLean.W.PATH007.AreaBorel
public import SFLean.W.PATH007.AreaIncrement
public import SFLean.W.PATH009.GaussianLattice
public import SFLean.W.PATH010.Representative
public import SFLean.W.PATH011.KilledSymmetry
public import SFLean.W.PATH012.Kernel
public import SFLean.W.PATH013.Domains
public import SFLean.W.PATH013.Winding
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
public import SFLean.W.PATH038.SectorShear
public import SFLean.W.PATH039.RawLaplace
public import SFLean.W.PATH040.WeightedShear

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace SFLean.Full.W.SLW003
open SFLean.Full.Defs.Paths SFLean.Full.Winding

theorem bridge_small_ball : BridgeSmallBallStatement :=
  assemble_small_ball OAIBridge.gaussian_series
    SFLean.Full.W.PATH022.SeriesTailControlStatement_holds
    SFLean.Full.W.PATH022.SeriesHeadSmallStatement_holds
    SFLean.Full.W.PATH020.SeriesHeadTailIndependentStatement_holds
    SFLean.Full.W.PATH021.SeriesSmallBallStatement_holds

theorem euclidean_bridge_split : EuclideanBridgeSplitStatement :=
  assemble_euclidean_split OAIBridge.bridge_projection
    SFLean.Full.W.PATH017.SplitMeasureExtStatement_holds
    SFLean.Full.W.PATH019.SplitBridgeFiniteStatement_holds
    SFLean.Full.W.PATH018.SplitFiniteDimensionalStatement_holds

theorem displacement_measurable : LiftDisplacementMeasurableStatement :=
  SFLean.Full.W.PATH013.measurable_displacement lift_exists lift_displacement_unique

theorem torus_moments (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (hstd : SFLean.Full.Slabs.TorusStanding N L a) :
    MemLp (winding N L) 2 (bose N L a β) := by
  have hjoint : EuclideanKernelMeasurableStatement :=
    SFLean.Full.W.PATH013.measurable_euclideanBridge
  have hdom := SFLean.Full.W.PATH013.DomainMeasurableStatement_holds
  have hrep := SFLean.Full.W.PATH010.BridgeRepresentativeStatement_holds
  have hfinite := SFLean.Full.W.PATH024.NormalizerFiniteStatement_holds
    SFLean.Full.W.PATH009.GaussianLatticeBoundStatement_holds
    OAIBridge.euclidean_endpoint N L a β hstd
  have hpositive := SFLean.Full.W.PATH023.NormalizerPositiveStatement_holds
    hdom bridge_small_ball N L a β hstd
  have hover := assemble_overlap hjoint hrep hdom euclidean_bridge_split
    SFLean.Full.W.PATH012.TorusKilledSplitStatement_holds
    SFLean.Full.W.PATH011.TorusKilledSymmetryStatement_holds
    SFLean.Full.W.PATH024.SymmetrizedKernelSplitStatement_holds
    SFLean.Full.W.PATH028.KernelTranslationStatement_holds
    SFLean.Full.W.PATH024.PartitionDiagonalStatement_holds
    SFLean.Full.W.PATH026.OverlapFactorizationStatement_holds
    SFLean.Full.W.PATH028.TranslationPreservingStatement_holds
    SFLean.Full.W.PATH025.KernelBorelStatement_holds
    SFLean.Full.W.PATH027.OverlapCauchyStatement_holds
    SFLean.Full.W.PATH028.OverlapLatticeStatement_holds N L a β hstd hfinite
  have hidentity (t : R3) :
      laplace (bose N L a β) (winding N L) t =
        gaussianBound N L β t * overlap N L a β (shearVector L β t) /
          partition N L a β := by
    rw [laplace_normalize, SFLean.Full.W.PATH039.RawLaplaceStatement_holds
      lift_exists lift_displacement_unique OAIBridge.euclidean_endpoint
      SFLean.Full.W.PATH013.WindingSectorStatement_holds
      normalized_shear gaussian_square SFLean.Full.W.PATH040.WeightedShearStatement_holds
      shear_survival SFLean.Full.W.PATH038.SectorShearStatement_holds
      hjoint hrep hdom displacement_measurable winding_measurable]
  have hlaplace := laplace_of_overlap N L a β hpositive hfinite hover hidentity lattice_shear
  exact winding_memLp N L a β (bose_probability N L a β hpositive hfinite)
    (winding_measurable displacement_measurable N L) (fun t => (hlaplace t).2.2.1)

theorem container_moments (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (x₀ : R3) (β : Duration) (hstd : SFLean.Full.Slabs.ContainerStanding N L a Ω) :
    MemLp (area N x₀) 2 (containerBose N L a Ω β) := by
  obtain ⟨hN, ha, hopen, hbounded, hnonempty, hallowed⟩ := hstd
  obtain ⟨hz, hf⟩ := SFLean.Full.W.PATH005.ContainerNormalizerStatement_holds
    SFLean.Full.W.PATH013.DomainMeasurableStatement_holds bridge_small_ball
    N L a Ω β hN ha hopen hbounded hnonempty hallowed
  exact (SFLean.Full.W.PATH006.ContainerAreaStatement_holds
    SFLean.Full.W.PATH007.AreaBorelStatement_holds
    SFLean.Full.W.PATH001.AreaMidpointStatement_holds
    SFLean.Full.W.PATH007.AreaIncrementIdentityStatement_holds
    SFLean.Full.W.PATH002.AreaIncrementBoundStatement_holds
    SFLean.Full.W.PATH003.AreaConvergenceStatement_holds
    SFLean.Full.W.PATH004.AreaEndpointBoundStatement_holds
    N L a Ω β x₀ hN ha hopen hbounded hnonempty hallowed hz hf).2.1

theorem FullObservableMomentsStatement_holds :
    SFLean.Full.Slabs.FullObservableMomentsStatement := by
  constructor
  · intro N L a hstd β
    exact torus_moments N L a β hstd
  · intro N L a Ω x₀ hstd β
    exact container_moments N L a Ω x₀ β hstd

end SFLean.Full.W.SLW003
