module

public import SFLean.Full.Fix2.LTOR.SamplingNodes
public import SFLean.Full.ThermalLocal.TrialCorrespondence
public import OAI.Analysis.HardSphere.Bridges.NumericalSupply

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.F2LTO011

open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem torusDistance_project_le_norm (L : Length) (x y : R3) :
    torusDistance L (project L x) (project L y) ≤ ‖x-y‖ := by
  rw [EuclideanSpace.norm_eq]
  unfold torusDistance
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro c _
  have hc : dist (project L x c) (project L y c) ≤ |x c-y c| := by
    change dist (x c : AddCircle L.val) (y c : AddCircle L.val) ≤ _
    rw [dist_eq_norm, ← AddCircle.coe_sub]
    exact QuotientAddGroup.norm_mk_le_norm
  simpa only [Real.norm_eq_abs, PiLp.sub_apply, sq_abs] using
    pow_le_pow_left₀ dist_nonneg hc 2

theorem diameterOn_bddAbove (p : SlabParams) (ω : RowPath p) (A : Set Time) :
    BddAbove {d | ∃ u ∈ A, ∃ v ∈ A, d = ‖lift p ω u-lift p ω v‖} := by
  refine ⟨2*‖lift p ω‖, ?_⟩
  rintro d ⟨u,_,v,_,rfl⟩
  exact (norm_sub_le _ _).trans (by
    linarith [ContinuousMap.norm_coe_le_norm (lift p ω) u,
      ContinuousMap.norm_coe_le_norm (lift p ω) v])

theorem norm_sub_le_diameterOn (p : SlabParams) (ω : RowPath p) (A : Set Time)
    {u v : Time} (hu : u ∈ A) (hv : v ∈ A) :
    ‖lift p ω u-lift p ω v‖ ≤ diameterOn p ω A :=
  le_csSup (diameterOn_bddAbove p ω A) ⟨u,hu,v,hv,rfl⟩

theorem diameterOn_nonneg (p : SlabParams) (ω : RowPath p) {A : Set Time}
    (hA : A.Nonempty) : 0 ≤ diameterOn p ω A := by
  obtain ⟨u,hu⟩ := hA
  simpa using norm_sub_le_diameterOn p ω A hu hu

theorem torusDistance_le_lift (p : SlabParams) (ω : RowPath p) (u v : Time) :
    torusDistance (side p) (ω u) (ω v) ≤ ‖lift p ω u-lift p ω v‖ := by
  have hz : isLift (side p) ω (lift p ω) :=
    Classical.epsilon_spec (SFLean.Full.Defs.Paths.lift_exists (side p) ω)
  have he (s : Time) : project (side p) (lift p ω s) = ω s := funext (hz s)
  rw [←he u, ←he v]
  exact torusDistance_project_le_norm (side p) _ _

theorem intervalDiameter_le_diameterOn (p : SlabParams) (ω : RowPath p)
    (a b : Time) (A : Set Time)
    (hA : ∀ q : Time, OAI.HardSphere.PathCutoff.intervalTime a b q ∈ A) :
    OAI.HardSphere.PathCutoff.intervalDiameter a b
      (SFLean.Full.ThermalLocal.oneCurve ω) ≤ diameterOn p ω A := by
  apply OAI.HardSphere.PathCutoff.intervalDiameter_le a b _
    (diameterOn_nonneg p ω ⟨_,hA zeroTime⟩)
  intro s q
  exact (torusDistance_le_lift p ω _ _).trans
    (norm_sub_le_diameterOn p ω A (hA s) (hA q))

theorem mesh_diameter_le (p : SlabParams) (ω : RowPath p) (j : Fin (2*mt p)) :
    OAI.HardSphere.PathCutoff.intervalDiameter 0 1
      (OAI.HardSphere.PathCutoff.meshSegment j (SFLean.Full.ThermalLocal.oneCurve ω)) ≤
        diameterOn p ω (meshWindow p j.val) := by
  have hj : (0 : ℝ) < 2*(mt p : ℝ) := by exact_mod_cast j.pos
  have htime (q : Time) : OAI.HardSphere.PathCutoff.meshTime j q ∈ meshWindow p j.val := by
    change (j.val : ℝ)/(2*(mt p : ℝ)) ≤ ((j.val : ℝ)+q.val)/((2*mt p : ℕ) : ℝ) ∧
      ((j.val : ℝ)+q.val)/((2*mt p : ℕ) : ℝ) ≤ (j.val+1 : ℕ)/(2*(mt p : ℝ))
    push_cast
    constructor <;> apply (div_le_div_iff_of_pos_right hj).mpr
    · linarith [q.property.1]
    · linarith [q.property.2]
  apply OAI.HardSphere.PathCutoff.intervalDiameter_le 0 1 _
    (diameterOn_nonneg p ω ⟨_,htime zeroTime⟩)
  intro s q
  exact (torusDistance_le_lift p ω _ _).trans
    (norm_sub_le_diameterOn p ω _ (htime _) (htime _))

theorem standing_alpha_pos (p : SlabParams) (hp : standing p) : 0 < p.α := by
  have ha := hp.2.2.2.2.1.1
  have hb := hp.1.1
  linarith

theorem standing_r_pos (p : SlabParams) (hp : standing p) : 0 < r p :=
  div_pos (standing_alpha_pos p hp) (by linarith [hp.2.2.2.1])

theorem standing_mt_pos (p : SlabParams) (hp : standing p) : 0 < mt p :=
  Nat.ceil_pos.mpr (div_pos p.t.property (sq_pos_of_pos (standing_r_pos p hp)))

def endpoint (p : SlabParams) : Time :=
  SFLean.Full.ThermalLocal.clampTime ((D p)⁻¹/(2*p.t.val))

def legEndpoint (p : SlabParams) : Time :=
  SFLean.Full.ThermalLocal.clampTime ((D p)⁻¹/p.t.val)

theorem endpoint_val (p : SlabParams) (hp : standing p) :
    (endpoint p).val = (D p)⁻¹/(2*p.t.val) := by
  have hD : 0 < D p := by linarith [hp.2.2.2.1]
  have ht := p.t.property
  have hwin := hp.2.2.2.2.2.2.2.1.2.2.1
  apply SFLean.Full.ThermalLocal.clampTime_val (by positivity)
  apply (div_le_one (by linarith [p.t.property])).mpr
  linarith

theorem legEndpoint_val (p : SlabParams) (hp : standing p) :
    (legEndpoint p).val = (D p)⁻¹/p.t.val := by
  have hD : 0 < D p := by linarith [hp.2.2.2.1]
  have ht := p.t.property
  have hwin := hp.2.2.2.2.2.2.2.1.2.2.1
  apply SFLean.Full.ThermalLocal.clampTime_val (by positivity)
  apply (div_le_one p.t.property).mpr
  linarith

theorem endpoint_eq_prefix (p : SlabParams) (hp : standing p) :
    endpoint p = OAI.HardSphere.Wiener.prefixTime OAI.HardSphere.Bridge.midpointTime
      (legEndpoint p) := by
  apply Subtype.ext
  change (endpoint p).val = (1/2 : ℝ)*(legEndpoint p).val
  rw [endpoint_val p hp, legEndpoint_val p hp]
  ring

theorem regular_to_donor (p : SlabParams) (hp : standing p) (ω : RowPath p)
    (hω : regular p ω) :
    OAI.HardSphere.PathCutoff.Regular (2*mt p) (r p) (D p^(1/12 : ℝ)) p.sc.Creg
      (endpoint p) (s0 p/8) (SFLean.Full.ThermalLocal.oneCurve ω) := by
  have hr := standing_r_pos p hp
  have hn : (0 : ℝ) < 2*(mt p : ℝ) := by
    exact mul_pos (by norm_num) (Nat.cast_pos.mpr (standing_mt_pos p hp))
  have hm (j : Fin (2*mt p)) :
      OAI.HardSphere.PathCutoff.diameterRatio (r p)
        (OAI.HardSphere.PathCutoff.meshSegment j (SFLean.Full.ThermalLocal.oneCurve ω)) ≤
          oscillation p ω j.val :=
    div_le_div_of_nonneg_right (mesh_diameter_le p ω j) hr.le
  refine ⟨⟨fun j => (hm j).trans (hω.1 j.val (Finset.mem_range.mpr j.isLt)), ?_⟩, ?_, ?_⟩
  · calc
      _ ≤ ∑ j : Fin (2*mt p), (1+oscillation p ω j.val)^3 := by
        apply Finset.sum_le_sum
        intro j _
        unfold OAI.HardSphere.PathCutoff.cubicCost
        apply pow_le_pow_left₀ _ (by linarith [hm j]) 3
        unfold OAI.HardSphere.PathCutoff.diameterRatio
        have hd := OAI.HardSphere.PathCutoff.intervalDiameter_nonneg 0 1
          (OAI.HardSphere.PathCutoff.meshSegment j (SFLean.Full.ThermalLocal.oneCurve ω))
        positivity
      _ ≤ _ := by
        rw [Fin.sum_univ_eq_sum_range (fun k => (1+oscillation p ω k)^3) (2*mt p)]
        have havg := (div_le_iff₀ hn).mp hω.2.1
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using havg
  · apply (intervalDiameter_le_diameterOn p ω 0 (endpoint p) (firstWindow p) ?_).trans hω.2.2.1
    intro q
    change (1-q.val)*0+q.val*(endpoint p).val ≤ (D p)⁻¹/(2*p.t.val)
    rw [← endpoint_val p hp]
    nlinarith [q.property.2, (endpoint p).property.1]
  · apply (intervalDiameter_le_diameterOn p ω
      (OAI.HardSphere.Wiener.reverseTime (endpoint p)) 1 (lastWindow p) ?_).trans hω.2.2.2
    intro q
    change 1-(D p)⁻¹/(2*p.t.val) ≤ (1-q.val)*(1-(endpoint p).val)+q.val*1
    rw [← endpoint_val p hp]
    nlinarith [q.property.1, (endpoint p).property.1]

end SFLean.Full.W.F2LTO011
