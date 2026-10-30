module

public import SFLean.Full.NCRI.PhysicalAssembly
public import SFLean.Full.NCRI.GeometryEasy
public import SFLean.Full.NCRI.RescalingEasy
public import SFLean.Full.NCRI.ConditionalArea
public import SFLean.Full.NCRI.ScalarRescaling
public import SFLean.Full.NCRI.ConstructionAssembly
public import SFLean.Full.NCRI.GroupSelection

@[expose] public section

/-! Theorem 1.2 and Remark 1.7 from explicit concrete node statements.
This is the architecture assembly; open nodes remain visible theorem arguments.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.NCRI

theorem ncri_assembly (s : Spatial) (hs : bridgeSpatial s)
    (hLocal : Local.PackageStatement)
    (hRouting : AreaRoutingStatement) (hRouteArea : AreaRouteDictionaryStatement)
    (hScales : ScaleThresholdStatement)
    (hRouteSelect : RouteSelectionStatement) (hThermalSelect : ThermalSelectionStatement s)
    (hDensitySelect : DensitySelectionStatement)
    (hSupply : ContainerJointSupplyStatement s)
    (hShape : ShapeScaleStatement) (hShapeRotation : ShapeRotationStatement)
    (hCorner : NearestCornerStatement) (hCube : CubeRadiusStatement) (hDepth : CubeDepthStatement)
    (hPack : PackingStatement) (hNorm : NormalizerStatement) (hSlabL2 : SlabL2Statement)
    (hSingle : SingleCollisionStatement) (hEligible : EligibleCountStatement)
    (hUseful : UsefulListStatement) (hModelBridge : ContainerModelBridgeStatement s)
    (hSurgery : GenericSurgeryStatement) (hGainId : MarkedGainIdentityStatement)
    (hHCR : ContainerSlabHCRStatement) (hPoint : MovePointwiseStatement)
    (hBridgeL1 : BridgeL1Statement) (hMixture : ConditionalMixtureStatement)
    (hDilation : DilationVarianceStatement)
    (hRay : CovarianceRayleighStatement) (hRotationLaw : RotationLawStatement)
    (hRotationArea : RotationAreaStatement) (hMeas : AreaMeasurableStatement)
    (hAlign : AlignDirectionStatement) (hIdentity : RotationIdentityStatement)
    (hPosition : PositionDensityStatement) (hGibbs : GibbsPositionStatement)
    (hAxisNull : AxisNullStatement) (hRadius : RadiusStatement)
    (hMultiplier : AxisMultiplierBoundStatement) : ThmMainNcriStatement s := by
  have hDet := deterministic_supply s hs hEligible hUseful
  have hSelect := parameter_selection s hRouteSelect hThermalSelect group_selection hDensitySelect
  have hConstruct := container_construction s hSelect hModelBridge
  have hScaled := scaled_family s hs hLocal hRouting hRouteArea hScales container_volume hShape hShapeRotation height_bounds
    hCorner hCube hDepth hPack hNorm hSlabL2 hSingle hDet hSupply hConstruct
    hSurgery hGainId hHCR hPoint (conditional_area hBridgeL1) hMixture
  have hCoordinate := physical_coordinate_family s hs.1 container_volume interior_ball
    hShapeRotation ball_rotation height_bounds common_threshold hPack rotated_configuration
    configuration_dilation hDilation scalar_rescaling physical_power physical_normalization hScaled
  have hRotate := directional_rotation hRotationLaw hRotationArea hMeas
  have hInertia := classical_inertia hPosition hGibbs hAxisNull hRadius hMultiplier
  have hα : 0 < s.alpha0 := by linarith [hs.1.1]
  exact headline_of_coordinate_family s hα container_volume hRay hRotate hAlign hIdentity hInertia hCoordinate

end SFLean.Full.NCRI
