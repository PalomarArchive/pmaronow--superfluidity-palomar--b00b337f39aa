module

public import SFLean.Full.Fix2.LTOR.Events
public import SFLean.Full.Torus.Parameters
public import SFLean.Full.Fix2.LTOR.Spatial
public import SFLean.Full.Fix2.LTOR.SamplingNodes

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators Classical
namespace SFLean.Full.Fix2.LTOR
open SFLean.Full.Defs.Paths SFLean.Full.Torus

def ThermalGuaranteesV2 (c : ThermalChoice) : Prop :=
  TorusJointAt c.sc c.p1 c.H c.t.val c.D0 ∧
  (∀ p, standing p → p.sc = c.sc → p.t = c.t → c.D0 ≤ D p → UsefulAtV2 p c.H) ∧
  (∀ p, standing p → p.sc = c.sc → p.t = c.t → OneOpponentAt p c.Ct ∧ InsertionAt p c.Ct)

def PreparedV2 (c : Choices) : Prop :=
  ChoiceBounds c ∧ ThermalGuaranteesV2 c.toThermalChoice ∧ RouteSource c.toRouteChoice

def ThermalSelectionStatementV2 (sc : SFLean.Skeleton.Spatial) : Prop :=
  SpatialLocalConditionsV2 sc → TorusSupplyStatementV2 sc → DeterministicUsefulnessStatementV2 sc →
  SlabInsertionStatement → CertificateMonotonicityStatement →
  ∀ rc : RouteChoice, RouteBounds rc →
    ∃ c : ThermalChoice, c.toRouteChoice = rc ∧ c.sc = sc ∧ ThermalBounds c ∧ ThermalGuaranteesV2 c

theorem thermal_selection_v2 (sc : SFLean.Skeleton.Spatial) :
    ThermalSelectionStatementV2 sc := by
  intro hsc hsupply huse hins hmono rc hrc
  have hp1 : rc.p1 ∈ Ioo (0 : ℝ) 1 := by
    rcases hrc with ⟨he,hp,hph,h1,h1h,rest⟩
    exact ⟨h1,by linarith⟩
  obtain ⟨H,hH,tb,htb,hs⟩ := hsupply.2 rc.p1 hp1
  let H' := max H sc.ℓ
  have hH' : 0 < H' := hH.trans_le (le_max_left _ _)
  obtain ⟨tu,htu,hu⟩ := huse hsc H' hH'
  let t : Duration := ⟨min tb tu,lt_min htb.1 htu.1⟩
  have ht : t.val ∈ Ioc (0 : ℝ) 1 := ⟨t.property,(min_le_left _ _).trans htb.2⟩
  obtain ⟨Ds,hDs,hjoint⟩ := hs t.val ⟨t.property,min_le_left _ _⟩
  obtain ⟨Du,hDu,huseful⟩ := hu t.val ⟨t.property,min_le_right _ _⟩
  obtain ⟨Ct,hCt,hins'⟩ := hins sc.α0 t.val ht
  let D0 := max Ds Du
  have hD0 : 2 < D0 := hDs.trans_le (le_max_left _ _)
  let c : ThermalChoice := ⟨rc,sc,H',t,D0,Ct⟩
  have hq : 0 < usefulFraction c := by
    change 0 < 9*sc.ℓ/(20*H')
    exact div_pos (mul_pos (by norm_num) hsc.1.2.1) (mul_pos (by norm_num) hH')
  have hq1 : usefulFraction c ≤ 1 := by
    change 9*sc.ℓ/(20*H') ≤ 1
    apply (div_le_one (mul_pos (by norm_num : (0 : ℝ) < 20) hH')).2
    have hh : sc.ℓ ≤ H' := le_max_right _ _
    linarith [hsc.1.2.1]
  refine ⟨c,rfl,rfl,⟨hrc,hsc.1,hH',le_max_right _ _,ht.2,hD0,hCt,hq,hq1⟩,?_,?_,?_⟩
  · intro p hpsc hK hN hD hden hpt hα hβ hT
    have hJ := hjoint p hpsc hK hN hD ((le_max_left _ _).trans hden) hpt hα hβ hT
    intro A
    apply (measure_mono ?_).trans (hJ A)
    intro s hs' v hv hc
    exact hs' v hv (hmono p (by linarith) H H' (le_max_left _ _) v s hc)
  · intro p hstand hpsc hpt hden
    apply huseful p hstand hpsc (congrArg Subtype.val hpt) ((le_max_right _ _).trans hden)
  · intro p hstand hpsc hpt
    exact hins' p hstand (congrArg SFLean.Skeleton.Spatial.α0 hpsc) (congrArg Subtype.val hpt)

def ParameterSelectionStatementV2 (sc : SFLean.Skeleton.Spatial) : Prop :=
  SpatialLocalConditionsV2 sc → TorusSupplyStatementV2 sc → ∃ c : Choices, c.sc = sc ∧ PreparedV2 c

theorem assemble_parameters_v2 (sc : SFLean.Skeleton.Spatial)
    (hroutes : SFLean.Full.Routes.H5PackageStatement) (hroute : RouteSelectionStatement)
    (huse : DeterministicUsefulnessStatementV2 sc) (hins : SlabInsertionStatement)
    (hmono : CertificateMonotonicityStatement) (hthermal : ThermalSelectionStatementV2 sc)
    (hscale : LocalScaleThresholdStatement) (hdensity : DensitySelectionStatement) :
    ParameterSelectionStatementV2 sc := by
  intro hsc hsupply
  obtain ⟨rc,hrc,hsource⟩ := hroute hroutes
  obtain ⟨tc,htc,hsc',hb,ht⟩ := hthermal hsc hsupply huse hins hmono rc hrc
  obtain ⟨gc,hgc,hgb⟩ := group_selection tc hb
  obtain ⟨c,hc,hcb⟩ := hdensity hscale gc hgb
  have he : c.toThermalChoice = tc := by
    change c.toGroupChoice.toThermalChoice = tc
    rw [hc,hgc]
  refine ⟨c,?_,hcb,?_,?_⟩
  · change c.toThermalChoice.sc = sc
    rw [he,hsc']
  · rw [he]
    exact ht
  · change RouteSource c.toThermalChoice.toRouteChoice
    rw [he,htc]
    exact hsource

end SFLean.Full.Fix2.LTOR
