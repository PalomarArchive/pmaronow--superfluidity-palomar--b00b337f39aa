module

public import SFLean.Full.ThermalLocal.BridgeNodes
public import SFLean.Full.ThermalLocal.Useful

@[expose] public section

/-! The bridge scale limit and assembly of the two literal single-path bounds. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace SFLean.Full.ThermalLocal
open SFLean.Full.Defs.Paths

theorem bridge_scale_eventually : BridgeScaleEventuallyStatement := by
  intro A b t hA hb ht
  obtain ⟨D₀,hD₀⟩ := eventually_atTop.mp (OAI.HardSphere.Bridge.source_trial_geometry hA hb ht)
  refine ⟨max 1 D₀,le_max_left _ _,?_⟩
  intro D α hDD hα hαA C ell theta H
  rcases hD₀ D ((le_max_right _ _).trans hDD) α hα hαA with
    ⟨hD,hn,hr,hsmall,hτ,hnscale,hw0,hw1,hwindow,hlarge,hdrift,hdrift',hwin,hrelax,hiso⟩
  exact ⟨hn,hr,hsmall,hτ,hnscale,hwindow,hlarge,by
    norm_num [halfMesh, radius] at hdrift ⊢
    exact hdrift,hiso⟩

theorem assemble_single_trial (hmesh : TrialMeshCollisionStatement)
    (hscale : CollisionScaleStatement) : SingleTrialCollisionStatement := by
  intro b Alo A C hb hAlo hA hC
  obtain ⟨Q₀,hQ₀,hmesh⟩ := hmesh
  have hC1 : 1 ≤ C := threshold_positive.le.trans hC
  obtain ⟨Q,hQ,hscale⟩ := hscale Q₀ C hQ₀ hC1
  refine ⟨Q,hQ,?_⟩
  intro t ht ht1
  obtain ⟨D₁,hD₁,hgeom⟩ := geometry_eventually A b t hA hb ht
  obtain ⟨D₂,hD₂,hM⟩ := bridge_scale_eventually A b t hA hb ht
  refine ⟨max D₁ D₂,hD₁.trans (le_max_left _ _),?_⟩
  intro D α hDD hαlo hαA p L hL c y z j hy hz obstacle hreg hsepY hsepZ
  have hα : 0 < α := hAlo.trans_le hαlo
  have h1 := (le_max_left _ _).trans hDD
  have h2 := (le_max_right _ _).trans hDD
  have hp : GeometryConditions L p := hgeom D α h1 hα hαA L hL C 0 0 0
  exact (hmesh p L hp hL (by linarith) (hM D α h2 hα hαA C 0 0 0)
    c y z j hy hz obstacle hreg hsepY hsepZ).trans (ENNReal.ofReal_le_ofReal
      (hscale p rfl (hD₁.trans h1) ht.le (div_pos hα hp.1).le))

theorem assemble_single_reference (hmesh : ReferenceMeshCollisionStatement)
    (hscale : CollisionScaleStatement) : SingleReferenceCollisionStatement := by
  intro b Alo A C hb hAlo hA hC
  obtain ⟨Q₀,hQ₀,hmesh⟩ := hmesh
  have hC1 : 1 ≤ C := threshold_positive.le.trans hC
  obtain ⟨Q,hQ,hscale⟩ := hscale Q₀ C hQ₀ hC1
  refine ⟨Q,hQ,?_⟩
  intro t ht ht1
  obtain ⟨D₁,hD₁,hgeom⟩ := geometry_eventually A b t hA hb ht
  obtain ⟨D₂,hD₂,hM⟩ := bridge_scale_eventually A b t hA hb ht
  refine ⟨max D₁ D₂,hD₁.trans (le_max_left _ _),?_⟩
  intro D α hDD hαlo hαA p L hL c y z hy hz obstacle hreg hsepY hsepZ
  have hα : 0 < α := hAlo.trans_le hαlo
  have h1 := (le_max_left _ _).trans hDD
  have h2 := (le_max_right _ _).trans hDD
  have hp : GeometryConditions L p := hgeom D α h1 hα hαA L hL C 0 0 0
  exact (hmesh p L hp hL (by linarith) (hM D α h2 hα hαA C 0 0 0)
    c y z hy hz obstacle hreg hsepY hsepZ).trans (ENNReal.ofReal_le_ofReal
      (hscale p rfl (hD₁.trans h1) ht.le (div_pos hα hp.1).le))

end SFLean.Full.ThermalLocal
