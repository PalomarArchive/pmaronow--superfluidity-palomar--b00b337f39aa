module

public import SFLean.Full.Fix2.LNCR.Choices
public import SFLean.Full.NCRI.ConstructionAssembly
public import SFLean.Full.NCRI.ScaledAssembly

@[expose] public section

/-! Construction and Proposition 11.9 for the selected tuple. -/
noncomputable section
open MeasureTheory Set
namespace SFLean.Full.Fix2.LNCR
open SFLean.Full.NCRI

def ContainerConstructionStatementV2 (s : Spatial) : Prop :=
  selectedSpatial s → Local.PackageStatement → AreaRoutingStatement → AreaRouteDictionaryStatement →
  ScaleThresholdStatement →
  VolumeStatement → ShapeScaleStatement → ShapeRotationStatement →
  HeightBoundsStatement → NearestCornerStatement → CubeRadiusStatement → CubeDepthStatement →
  PackingStatement → NormalizerStatement → SlabL2Statement →
  SingleCollisionStatement → DeterministicSupplyStatement s →
  ∃ δ : Duration, δ.val ≤ 2 ∧ ∃ Dmin : ℝ, 2 < Dmin ∧
    s.alpha0/(16*Real.log Dmin) ≤ 1/4 ∧ ∃ Csharp : ℝ, 0 < Csharp ∧ ∃ H₀ : ℕ,
    ∀ (Ω : Set R3), geometric Ω → ∀ (x : R3) (R : ℝ), 0 < R →
    Metric.closedBall x (2*R) ⊆ Ω → ∀ K : LatticeScale,
    volumeConditions Ω R δ H₀ K → ∀ (N : ℕ) (α : ℝ) (T : Temperature),
    scaledConditions s Ω N K α T δ Dmin → ∃ W : MarkedSlab N,
    markedPhysical W Ω (latticeLength K) (α/density Ω N (latticeLength K)) T δ ∧
    markedInput W (height R K.val) (density Ω N (latticeLength K)) Csharp ∧
    markedRouteBounds W (height R K.val) ∧
    rowRegular W.sourceRows false δ (lowerRowMass (δ.val/2)) ∧
    rowRegular W.targetRows true δ (lowerRowMass (δ.val/2)) ∧
    rowIdentity W.moves W.sourceRows false ∧ rowIdentity W.moves W.targetRows true

theorem container_construction_v2 (s : Spatial) (hSelect : ParameterSelectionStatementV2 s)
    (hModel : ContainerModelBridgeStatement s) : ContainerConstructionStatementV2 s := by
  intro hs hLocal hRoute hArea hScales hVolume hShape hShapeRot hHeight hCorner hCube hDepth
    hPack hNorm hL2 _hSingle hDet
  have hInsertion : Local.SlabInsertionStatement := by
    rcases hLocal with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_,_,_,_,_⟩
    exact h
  obtain ⟨c, hc⟩ := hSelect hs hRoute hInsertion hScales hDet
  have ht : c.t.val ≤ 1 := hc.1.1.1.2.2.2.2.1
  refine ⟨choiceDuration c, ?_, c.Dmin, hc.1.2.2.1, hc.1.2.2.2.1,
    comparisonConstant c.toGroupChoice, hc.1.2.2.2.2.1, c.H0, ?_⟩
  · dsimp [choiceDuration]
    linarith
  · have h := hModel hLocal hArea hVolume hShape hShapeRot hHeight hCorner hCube hDepth
      hPack hNorm hL2 c hc
    convert h using 1 <;>
      simp only [choiceDuration, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

theorem scaled_family_v2 (s : Spatial) (hs : selectedSpatial s)
    (hLocal : Local.PackageStatement)
    (hRouting : AreaRoutingStatement) (hRouteArea : AreaRouteDictionaryStatement)
    (hScales : ScaleThresholdStatement)
    (hVolume : VolumeStatement) (hShape : ShapeScaleStatement) (hRotShape : ShapeRotationStatement)
    (hHeight : HeightBoundsStatement) (hCorner : NearestCornerStatement)
    (hCube : CubeRadiusStatement) (hDepth : CubeDepthStatement)
    (hPack : PackingStatement) (hNorm : NormalizerStatement) (hL2 : SlabL2Statement)
    (hSingle : SingleCollisionStatement) (hDet : DeterministicSupplyStatement s)
    (hConstruct : ContainerConstructionStatementV2 s)
    (hSurgery : GenericSurgeryStatement) (hGainId : MarkedGainIdentityStatement)
    (hHCR : ContainerSlabHCRStatement) (hPoint : MovePointwiseStatement)
    (hConditional : ConditionalAreaStatement) (hMixture : ConditionalMixtureStatement) :
    ScaledFamilyStatement s := by
  obtain ⟨δ, hδ, Dmin, hD, hT, Csharp, hCs, H₀, hW⟩ :=
    hConstruct hs hLocal hRouting hRouteArea hScales hVolume hShape hRotShape hHeight hCorner hCube
      hDepth hPack hNorm hL2 hSingle hDet
  exact ⟨δ, hδ, Dmin, hD, hT, Csharp, hCs, H₀,
    scaled_coordinate hHeight hSurgery hGainId hHCR hPoint hConditional hMixture
      s hs.1.1 δ Dmin Csharp H₀ hD hCs hW⟩

/-- One common spatial witness precedes all the scaled containers. -/
def ScaledFamilyStatementV2 : Prop :=
  ∃ s : Spatial, bridgeSpatial s ∧ ScaledFamilyStatement s

theorem scaled_family_from_v2 (hSupply : ContainerJointSupplyStatementV2)
    (hLocal : Local.PackageStatement)
    (hRouting : AreaRoutingStatement) (hRouteArea : AreaRouteDictionaryStatement)
    (hScales : ScaleThresholdStatement)
    (hRouteSelect : RouteSelectionStatement) (hDensitySelect : DensitySelectionStatement)
    (hVolume : VolumeStatement) (hShape : ShapeScaleStatement) (hRotShape : ShapeRotationStatement)
    (hHeight : HeightBoundsStatement) (hCorner : NearestCornerStatement)
    (hCube : CubeRadiusStatement) (hDepth : CubeDepthStatement)
    (hPack : PackingStatement) (hNorm : NormalizerStatement) (hL2 : SlabL2Statement)
    (hSingle : SingleCollisionStatement) (hEligible : EligibleCountStatement) (hUseful : UsefulListStatement)
    (hModel : ∀ s : Spatial, selectedSpatial s → ContainerModelBridgeStatement s)
    (hSurgery : GenericSurgeryStatement) (hGainId : MarkedGainIdentityStatement)
    (hHCR : ContainerSlabHCRStatement) (hPoint : MovePointwiseStatement)
    (hConditional : ConditionalAreaStatement) (hMixture : ConditionalMixtureStatement) :
    ScaledFamilyStatementV2 := by
  obtain ⟨s, hs⟩ := hSupply
  have hDet := deterministic_supply s hs.1 hEligible hUseful
  have hSelect := parameter_selection_v2 s hRouteSelect group_selection hDensitySelect
  have hConstruct := container_construction_v2 s hSelect (hModel s hs)
  exact ⟨s, hs.1, scaled_family_v2 s hs hLocal hRouting hRouteArea hScales hVolume hShape
    hRotShape hHeight hCorner hCube hDepth hPack hNorm hL2 hSingle hDet hConstruct
    hSurgery hGainId hHCR hPoint hConditional hMixture⟩

end SFLean.Full.Fix2.LNCR
