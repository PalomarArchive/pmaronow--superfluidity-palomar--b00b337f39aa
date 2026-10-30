module

public import SFLean.Full.NCRI.BridgeNodes
public import SFLean.Full.Defs.Paths.OAIBridge
public import OAI.Analysis.HardSphere.Bridges.BridgeStrongRegular

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.LNX010
open SFLean.Full.NCRI
open OAI.HardSphere.PathCutoff (intervalTime liftedDiameter liftedDiameterMap)

def curve (p : Path) : C(Time, Fin 3 → ℝ) :=
  SFLean.Full.Defs.Paths.OAIBridge.forgetEuclidean p

def coordinates (p : Path) : Fin 3 → C(Time, ℝ) :=
  OAI.HardSphere.Bridge.pathCoordinates (curve p)

theorem curve_continuous : Continuous curve := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Path × Time => fun c : Fin 3 => p.1 p.2 c)
  fun_prop

theorem coordinates_continuous : Continuous coordinates := by
  apply continuous_pi
  intro c
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Path × Time => p.1 p.2 c)
  fun_prop

theorem intervalTime_mem (a b s : Time) (hab : a ≤ b) : intervalTime a b s ∈ Icc a b := by
  change a.val ≤ (1-s.val)*a.val+s.val*b.val ∧
    (1-s.val)*a.val+s.val*b.val ≤ b.val
  have hab' : a.val ≤ b.val := hab
  constructor <;> nlinarith [s.property.1, s.property.2]

theorem intervalTime_covers (a b : Time) (hab : a ≤ b) (u : Time) (hu : u ∈ Icc a b) :
    ∃ s : Time, intervalTime a b s = u := by
  by_cases he : a = b
  · subst b
    have heu : u = a := le_antisymm hu.2 hu.1
    subst u
    exact ⟨0, by ext; simp [intervalTime]⟩
  · have hlt : a.val < b.val := lt_of_le_of_ne hab (fun h => he (Subtype.ext h))
    have hu1 : a.val ≤ u.val := hu.1
    have hu2 : u.val ≤ b.val := hu.2
    let s : Time := ⟨(u.val-a.val)/(b.val-a.val),
      div_nonneg (sub_nonneg.mpr hu.1) (sub_pos.mpr hlt).le,
      (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)⟩
    refine ⟨s, ?_⟩
    apply Subtype.ext
    change (1-(u.val-a.val)/(b.val-a.val))*a.val+
      (u.val-a.val)/(b.val-a.val)*b.val = u.val
    field_simp [(sub_pos.mpr hlt).ne']
    ring

theorem liftedDiameterMap_eq_dist (a b : Time) (p : Path) (u v : Time) :
    liftedDiameterMap a b (coordinates p) (u,v) =
      dist (p (intervalTime a b u)) (p (intervalTime a b v)) := by
  simp only [liftedDiameterMap, coordinates, curve,
    OAI.HardSphere.Bridge.pathCoordinates, SFLean.Full.Defs.Paths.OAIBridge.forgetEuclidean,
    ContinuousMap.coe_mk, EuclideanSpace.dist_eq, Real.dist_eq, sq_abs]

theorem diameter_eq_lifted (a b : Time) (hab : a ≤ b) (p : Path) :
    diameter a b p = liftedDiameter a b (coordinates p) := by
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le (norm_nonneg _)
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    obtain ⟨u', rfl⟩ := intervalTime_covers a b hab u hu
    obtain ⟨v', rfl⟩ := intervalTime_covers a b hab v hv
    rw [← liftedDiameterMap_eq_dist]
    exact (le_abs_self _).trans
      (ContinuousMap.norm_coe_le_norm (liftedDiameterMap a b (coordinates p)) (u',v'))
  · apply (ContinuousMap.norm_le _ Metric.diam_nonneg).mpr
    rintro ⟨u,v⟩
    rw [liftedDiameterMap_eq_dist, Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
    apply Metric.dist_le_diam_of_mem
      ((isCompact_Icc.image p.continuous).isBounded)
    · exact mem_image_of_mem p (intervalTime_mem a b u hab)
    · exact mem_image_of_mem p (intervalTime_mem a b v hab)

theorem diameter_continuous (a b : Time) (hab : a ≤ b) :
    Continuous (diameter a b) := by
  have he : diameter a b = fun p => liftedDiameter a b (coordinates p) := by
    funext p
    exact diameter_eq_lifted a b hab p
  rw [he]
  exact (OAI.HardSphere.Bridge.liftedDiameter_continuous a b).comp coordinates_continuous

theorem meshPath_continuous {n : ℕ} (j : Fin n) : Continuous (meshPath j) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Path × Time => p.1 (meshTime j p.2))
  unfold meshTime
  fun_prop

theorem regular_measurable (s : Spatial) (D α t : ℝ) :
    MeasurableSet {p : Path | regular s D α t p} := by
  have hmesh (j : Fin (meshCount D α t)) :
      Continuous (fun p => diameter 0 1 (meshPath j p)/(α/D)) :=
    ((diameter_continuous 0 1 zero_le_one).comp (meshPath_continuous j)).div_const _
  have hm : MeasurableSet {p : Path | ∀ j : Fin (meshCount D α t),
      diameter 0 1 (meshPath j p)/(α/D) ≤ D^(1/12 : ℝ)} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (hmesh j).measurable measurable_const
  have ha : MeasurableSet {p : Path | (meshCount D α t : ℝ)⁻¹ *
      ∑ j : Fin (meshCount D α t), (1+diameter 0 1 (meshPath j p)/(α/D))^3 ≤ s.Creg} :=
    measurableSet_le (continuous_const.mul (continuous_finsetSum _
      (fun j _ => (continuous_const.add (hmesh j)).pow 3))).measurable measurable_const
  have hb : MeasurableSet {p : Path | diameter 0 (clampTime (D⁻¹/(2*t))) p ≤
      closeScale s D/8} :=
    measurableSet_le (diameter_continuous 0 _ (clampTime _).property.1).measurable measurable_const
  have hc : MeasurableSet {p : Path | diameter (reverseTime (clampTime (D⁻¹/(2*t)))) 1 p ≤
      closeScale s D/8} :=
    measurableSet_le (diameter_continuous _ 1 (reverseTime _).property.2).measurable measurable_const
  exact hm.inter (ha.inter (hb.inter hc))

end SFLean.Full.W.LNX010
