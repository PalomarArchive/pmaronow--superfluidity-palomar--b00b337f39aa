module

public import SFLean.Full.Contrib.CC01.Model.Route.SelectedModel
public import SFLean.Full.Contrib.CC01.NCRIClose.CloseCurrent3

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology
namespace SFLean.Full.Contrib.CC01.Model.Route
open SFLean.Full.NCRI SFLean.Full.Contrib.CC01.NCRI

theorem container_construction_selected
    (hMove : MoveProjectionStatement Concrete.F) (hSupport : MoveSupportStatement Concrete.F)
    (hRouteArea : RouteAreaStatement Concrete.F) (hRows : Concrete.RowBoundsStatement)
    (s : Spatial) : SFLean.Full.Fix2.LNCR.ContainerConstructionStatementV2 s := by
  intro hs hLocal _hRoute hArea hScales _hVolume _hShape _hShapeRot _hHeight _hCorner _hCube _hDepth
    _hPack _hNorm _hL2 _hSingle hDet
  have hInsertion : Local.SlabInsertionStatement := by
    rcases hLocal with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_,_,_,_,_⟩
    exact h
  obtain ⟨c, hc, hfull⟩ := select_parameters s hs hInsertion hScales hDet
  have ht : c.t.val ≤ 1 := hc.1.1.1.2.2.2.2.1
  refine ⟨choiceDuration c, ?_, c.Dmin, hc.1.2.2.1, hc.1.2.2.2.1,
    comparisonConstant c.toGroupChoice, hc.1.2.2.2.2.1, c.H0, ?_⟩
  · dsimp [choiceDuration]
    linarith
  · intro Ω hΩ x R hR hball K hv N α T hi
    let d : Context := ⟨s, c, Ω, x, R, K, N, α, T⟩
    have hd : d.ready := ⟨hc, hΩ, hR, hball, hv, hi⟩
    have h := selected_marked hMove hSupport hRouteArea hRows hLocal hArea d hd hfull
    simpa only [SelectedMarkedAt, Context.D, Context.H, Context.duration, d,
      choiceDuration, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using h

theorem area_family_selected
    (hMove : MoveProjectionStatement Concrete.F) (hSupport : MoveSupportStatement Concrete.F)
    (hRouteArea : RouteAreaStatement Concrete.F) (hRows : Concrete.RowBoundsStatement) :
    AreaFamilyStatement := by
  intro s hs hSupply
  have hsp := spatial_ranges s hs
  have hsup := supply_transport s hs hSupply
  have hFactor := SFLean.Full.W.CC01.ReferenceFactorizationStatement_holds
  have hLocal := local_package_from_leaves hFactor
    (source_row_disintegration
      (SFLean.Full.W.CC01.Source.sourceRowIdentity_of_referenceFactorization hFactor))
    SFLean.Full.W.CC01.VulnerableTailStatement_holds
    SFLean.Full.W.CC01.CollisionReversalAssemblyStatement_holds
  have hDet := deterministic_supply (spatial s) hsp
    SFLean.Full.W.LNX016.EligibleCountStatement_holds SFLean.Full.W.LNX015.UsefulListStatement_holds
  have hConstruct := container_construction_selected hMove hSupport hRouteArea hRows (spatial s)
  have hScaled := SFLean.Full.Fix2.LNCR.scaled_family_v2 (spatial s) ⟨hsp, hsup⟩ hLocal
    SFLean.Full.Contrib.CC01.NCRI.routing SFLean.Full.W.LNX058.AreaRouteDictionaryStatement_holds
    SFLean.Full.W.LNX009.ScaleThresholdStatement_holds container_volume
    SFLean.Full.W.LNX024.ShapeScaleStatement_holds SFLean.Full.W.LNX025.ShapeRotationStatement_holds
    height_bounds SFLean.Full.W.LNX025.NearestCornerStatement_holds
    SFLean.Full.W.LNX026.CubeRadiusStatement_holds SFLean.Full.W.LNX026.CubeDepthStatement_holds
    SFLean.Full.W.LNX053.PackingStatement_holds SFLean.Full.W.LNX055.NormalizerStatement_holds
    SFLean.Full.W.LNX003.SlabL2Statement_holds SFLean.Full.W.LNX014.SingleCollisionStatement_holds
    hDet hConstruct SFLean.Full.W.LNX050.GenericSurgeryStatement_holds
    SFLean.Full.W.LNX052.MarkedGainIdentityStatement_holds
    (slab_hcr_from_amplification SFLean.Full.W.CC01.SlabAmplificationStatement_holds)
    SFLean.Full.W.LNX020.MovePointwiseStatement_holds
    (conditional_area SFLean.Full.W.LNX002.BridgeL1Statement_holds)
    SFLean.Full.W.LNX020.ConditionalMixtureStatement_holds
  have hCoordinate := physical_coordinate_family (spatial s) hsp.1 container_volume interior_ball
    SFLean.Full.W.LNX025.ShapeRotationStatement_holds ball_rotation height_bounds common_threshold
    SFLean.Full.W.LNX053.PackingStatement_holds rotated_configuration configuration_dilation
    SFLean.Full.W.LNX008.DilationVarianceStatement_holds scalar_rescaling physical_power
    physical_normalization hScaled
  have hRotate := directional_rotation SFLean.Full.W.LNX004.RotationLawStatement_holds
    SFLean.Full.W.LNX007.RotationAreaStatement_holds SFLean.Full.W.LNX057.AreaMeasurableStatement_holds
  intro Ω hΩ
  obtain ⟨c₀, hc₀, c₁, hc₁, hC⟩ := hCoordinate Ω hΩ
  exact ⟨c₀, c₁, hc₀, hc₁, all_axes_uniform (spatial s) Ω c₀ c₁ hΩ container_volume
    SFLean.Full.W.LNX004.CovarianceRayleighStatement_holds hRotate
    SFLean.Full.W.LNX007.AlignDirectionStatement_holds hC⟩

end SFLean.Full.Contrib.CC01.Model.Route
