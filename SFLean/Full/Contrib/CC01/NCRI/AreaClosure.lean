module

public import SFLean.Full.Contrib.CC01.NCRI.Supply
public import SFLean.Full.Contrib.CC01.NCRI.Routes
public import SFLean.Full.Contrib.CC01.NCRI.LocalClosure
public import SFLean.Full.Contrib.CC01.NCRI.Amplification
public import SFLean.Full.Fix2.LNCR.Assembly
public import SFLean.W.LNX016.EligibleCount
public import SFLean.W.LNX015.UsefulList
public import SFLean.W.LNX017.Route
public import SFLean.W.LNX018.Density
public import SFLean.W.LNX058.AreaDictionary
public import SFLean.W.LNX009.ScaleThreshold
public import SFLean.W.LNX024.Geometry
public import SFLean.W.LNX025.ShapeRotation
public import SFLean.W.LNX025.NearestCorner
public import SFLean.W.LNX026.Geometry
public import SFLean.W.LNX053.Packing
public import SFLean.W.LNX055.Normalizer
public import SFLean.W.LNX003.Slab
public import SFLean.W.LNX014.SingleCollision
public import SFLean.W.LNX050.GenericSurgery
public import SFLean.W.LNX052.MarkedGain
public import SFLean.W.LNX020.Pointwise
public import SFLean.W.LNX002.Bridges
public import SFLean.W.LNX020.Mixture
public import SFLean.W.LNX008.DilationVariance
public import SFLean.W.LNX004.Covariance
public import SFLean.W.LNX004.Rotation
public import SFLean.W.LNX007.RotationArea
public import SFLean.W.LNX057.Physical
public import SFLean.W.LNX007.AlignDirection

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology
namespace SFLean.Full.Contrib.CC01.NCRI
open SFLean.Full.NCRI

/-- Physical marked models at the fixed tuple carrying the supplied estimate. -/
def ModelFamilyStatement : Prop :=
  ∀ s : SFLean.Full.Challenge.V2.NCRI.SpatialData,
    SFLean.Full.Challenge.V2.NCRI.NumericalLocalConditions s →
    SFLean.Full.Challenge.V2.NCRI.ContainerJointSupply s →
      ContainerModelBridgeStatement (spatial s)

theorem area_family_from_leaves
    (hFactor : Local.ReferenceFactorizationStatement)
    (hSource : Local.SourceRowDisintegrationStatement)
    (hVulnerable : Local.VulnerableTailStatement)
    (hFullCollision : Local.CollisionReversalAssemblyStatement)
    (hModel : ModelFamilyStatement) (hAmplify : SlabAmplificationStatement) :
    AreaFamilyStatement := by
  intro s hs hSupply
  have hsp := spatial_ranges s hs
  have hsup := supply_transport s hs hSupply
  have hLocal := local_package_from_leaves hFactor hSource hVulnerable hFullCollision
  have hDet := deterministic_supply (spatial s) hsp
    SFLean.Full.W.LNX016.EligibleCountStatement_holds SFLean.Full.W.LNX015.UsefulListStatement_holds
  have hSelect := SFLean.Full.Fix2.LNCR.parameter_selection_v2 (spatial s)
    SFLean.Full.W.LNX017.RouteSelectionStatement_holds group_selection SFLean.Full.W.LNX018.DensitySelectionStatement_holds
  have hConstruct := SFLean.Full.Fix2.LNCR.container_construction_v2 (spatial s)
    hSelect (hModel s hs hSupply)
  have hScaled := SFLean.Full.Fix2.LNCR.scaled_family_v2 (spatial s) ⟨hsp, hsup⟩ hLocal
    routing SFLean.Full.W.LNX058.AreaRouteDictionaryStatement_holds SFLean.Full.W.LNX009.ScaleThresholdStatement_holds container_volume
    SFLean.Full.W.LNX024.ShapeScaleStatement_holds SFLean.Full.W.LNX025.ShapeRotationStatement_holds height_bounds
    SFLean.Full.W.LNX025.NearestCornerStatement_holds SFLean.Full.W.LNX026.CubeRadiusStatement_holds SFLean.Full.W.LNX026.CubeDepthStatement_holds
    SFLean.Full.W.LNX053.PackingStatement_holds SFLean.Full.W.LNX055.NormalizerStatement_holds SFLean.Full.W.LNX003.SlabL2Statement_holds
    SFLean.Full.W.LNX014.SingleCollisionStatement_holds hDet hConstruct
    SFLean.Full.W.LNX050.GenericSurgeryStatement_holds SFLean.Full.W.LNX052.MarkedGainIdentityStatement_holds
    (slab_hcr_from_amplification hAmplify) SFLean.Full.W.LNX020.MovePointwiseStatement_holds
    (conditional_area SFLean.Full.W.LNX002.BridgeL1Statement_holds) SFLean.Full.W.LNX020.ConditionalMixtureStatement_holds
  have hCoordinate := physical_coordinate_family (spatial s) hsp.1 container_volume interior_ball
    SFLean.Full.W.LNX025.ShapeRotationStatement_holds ball_rotation height_bounds common_threshold
    SFLean.Full.W.LNX053.PackingStatement_holds rotated_configuration configuration_dilation
    SFLean.Full.W.LNX008.DilationVarianceStatement_holds scalar_rescaling physical_power physical_normalization hScaled
  have hRotate := directional_rotation SFLean.Full.W.LNX004.RotationLawStatement_holds SFLean.Full.W.LNX007.RotationAreaStatement_holds
    SFLean.Full.W.LNX057.AreaMeasurableStatement_holds
  intro Ω hΩ
  obtain ⟨c₀, hc₀, c₁, hc₁, hC⟩ := hCoordinate Ω hΩ
  exact ⟨c₀, c₁, hc₀, hc₁, all_axes_uniform (spatial s) Ω c₀ c₁ hΩ container_volume
    SFLean.Full.W.LNX004.CovarianceRayleighStatement_holds hRotate SFLean.Full.W.LNX007.AlignDirectionStatement_holds hC⟩

end SFLean.Full.Contrib.CC01.NCRI
