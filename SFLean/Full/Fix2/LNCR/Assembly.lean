module

public import SFLean.Full.Fix2.LNCR.Scaled
public import SFLean.Full.NCRI.Assembly

@[expose] public section

/-! Theorem 1.2 and the container clause of Remark 1.7 from existential supply. -/
noncomputable section
open MeasureTheory Set
namespace SFLean.Full.Fix2.LNCR
open SFLean.Full.NCRI

/-- The spatial tuple is existentially fixed before every container and physical parameter. -/
def ThmMainNcriStatementV2 : Prop :=
  ∃ s : Spatial, bridgeSpatial s ∧ ThmMainNcriStatement s

theorem ncri_assembly_at_v2 (s : Spatial) (hs : selectedSpatial s)
    (hLocal : Local.PackageStatement)
    (hRouting : AreaRoutingStatement) (hRouteArea : AreaRouteDictionaryStatement)
    (hScales : ScaleThresholdStatement)
    (hRouteSelect : RouteSelectionStatement) (hDensitySelect : DensitySelectionStatement)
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
  have hDet := deterministic_supply s hs.1 hEligible hUseful
  have hSelect := parameter_selection_v2 s hRouteSelect group_selection hDensitySelect
  have hConstruct := container_construction_v2 s hSelect hModelBridge
  have hScaled := scaled_family_v2 s hs hLocal hRouting hRouteArea hScales container_volume hShape
    hShapeRotation height_bounds hCorner hCube hDepth hPack hNorm hSlabL2 hSingle hDet hConstruct
    hSurgery hGainId hHCR hPoint (conditional_area hBridgeL1) hMixture
  have hCoordinate := physical_coordinate_family s hs.1.1 container_volume interior_ball
    hShapeRotation ball_rotation height_bounds common_threshold hPack rotated_configuration
    configuration_dilation hDilation scalar_rescaling physical_power physical_normalization hScaled
  have hRotate := directional_rotation hRotationLaw hRotationArea hMeas
  have hInertia := classical_inertia hPosition hGibbs hAxisNull hRadius hMultiplier
  have hα : 0 < s.alpha0 := by linarith [hs.1.1.1]
  exact headline_of_coordinate_family s hα container_volume hRay hRotate hAlign hIdentity
    hInertia hCoordinate

theorem ncri_assembly_v2 (hSupply : ContainerJointSupplyStatementV2)
    (hLocal : Local.PackageStatement)
    (hRouting : AreaRoutingStatement) (hRouteArea : AreaRouteDictionaryStatement)
    (hScales : ScaleThresholdStatement)
    (hRouteSelect : RouteSelectionStatement) (hDensitySelect : DensitySelectionStatement)
    (hShape : ShapeScaleStatement) (hShapeRotation : ShapeRotationStatement)
    (hCorner : NearestCornerStatement) (hCube : CubeRadiusStatement) (hDepth : CubeDepthStatement)
    (hPack : PackingStatement) (hNorm : NormalizerStatement) (hSlabL2 : SlabL2Statement)
    (hSingle : SingleCollisionStatement) (hEligible : EligibleCountStatement)
    (hUseful : UsefulListStatement)
    (hModelBridge : ∀ s : Spatial, selectedSpatial s → ContainerModelBridgeStatement s)
    (hSurgery : GenericSurgeryStatement) (hGainId : MarkedGainIdentityStatement)
    (hHCR : ContainerSlabHCRStatement) (hPoint : MovePointwiseStatement)
    (hBridgeL1 : BridgeL1Statement) (hMixture : ConditionalMixtureStatement)
    (hDilation : DilationVarianceStatement)
    (hRay : CovarianceRayleighStatement) (hRotationLaw : RotationLawStatement)
    (hRotationArea : RotationAreaStatement) (hMeas : AreaMeasurableStatement)
    (hAlign : AlignDirectionStatement) (hIdentity : RotationIdentityStatement)
    (hPosition : PositionDensityStatement) (hGibbs : GibbsPositionStatement)
    (hAxisNull : AxisNullStatement) (hRadius : RadiusStatement)
    (hMultiplier : AxisMultiplierBoundStatement) : ThmMainNcriStatementV2 := by
  obtain ⟨s, hs⟩ := hSupply
  exact ⟨s, hs.1, ncri_assembly_at_v2 s hs hLocal hRouting hRouteArea hScales hRouteSelect
    hDensitySelect hShape hShapeRotation hCorner hCube hDepth hPack hNorm hSlabL2 hSingle
    hEligible hUseful (hModelBridge s hs) hSurgery hGainId hHCR hPoint hBridgeL1 hMixture
    hDilation hRay hRotationLaw hRotationArea hMeas hAlign hIdentity hPosition hGibbs
    hAxisNull hRadius hMultiplier⟩

end SFLean.Full.Fix2.LNCR
