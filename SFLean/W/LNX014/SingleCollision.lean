module

public import SFLean.W.LNX014.Projection
public import SFLean.W.LNX014.CellGeometry
public import SFLean.W.LNX014.CollisionScale
public import OAI.Analysis.HardSphere.Bridges.PhysicalSuccess

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.LNX014

open SFLean.Full.NCRI
open OAI.HardSphere.Bridge (TrialCutoff TrialCollision hitConstant hitConstant_pos)

theorem clampTime_val {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    (clampTime a).val = a := by
  simp only [clampTime, max_eq_right ha.1, min_eq_right ha.2]

theorem half_clampTime {a t : ℝ} (ht : 0 < t) (ha : a/t ∈ Icc (0 : ℝ) 1) :
    OAI.HardSphere.Wiener.prefixTime OAI.HardSphere.Bridge.midpointTime
      (clampTime (a/t)) = clampTime (a/(2*t)) := by
  have hhalf : a/(2*t) ∈ Icc (0 : ℝ) 1 := by
    have he : a/(2*t) = (a/t)/2 := by ring
    rw [he]
    constructor <;> linarith [ha.1, ha.2]
  apply Subtype.ext
  change (1/2 : ℝ)*(clampTime (a/t)).val = (clampTime (a/(2*t))).val
  rw [clampTime_val ha, clampTime_val hhalf]
  ring

theorem projected_collision_event (L : Length) (s : Spatial) {D α t : ℝ}
    (hD : 0 < D) (hα : 0 < α) (ht : 0 < t) (v : Cell) (c : Path)
    (hw : D⁻¹/t ∈ Icc (0 : ℝ) 1) :
    confinedRegular s D α t v ∩ collision (α/D) c ⊆
      coordinates ⁻¹' {f | TrialCutoff L ⌈t/(α/D)^2⌉₊ (α/D)
          (D ^ (1/12 : ℝ)) s.Creg (clampTime (D⁻¹/t)) (closeScale s D/8)
          (WithLp.ofLp (center v)) f ∧ TrialCollision (α/D) (projected L c) f} := by
  rintro p ⟨⟨hp, hconf⟩, u, hhit⟩
  refine ⟨⟨?_, ?_⟩, u, (projection_distance_le L (p u) (c u)).trans hhit⟩
  · simpa only [meshCount, two_mul, half_clampTime ht hw, projected] using
      projected_regular L s hD hα ht p hp
  · intro a
    refine ⟨?_, (projection_distance_le L (p a) (center v)).trans (hconf a)⟩
    exact (coordinates_norm_le (p a-center v)).trans (hconf a)

theorem SingleCollisionStatement_holds : SFLean.Full.NCRI.SingleCollisionStatement := by
  intro s hs
  have hCreg : 0 < s.Creg := hs.1.2.2.2.2.2
  have hb : 0 < s.b := hs.1.2.2.2.2.1.1
  have halpha0 : 0 < 2*s.alpha0 := by linarith [hs.1.1]
  have hK : 0 < hitConstant := hitConstant_pos
  refine ⟨32*hitConstant*(s.Creg+8), by positivity, ?_⟩
  intro t ht
  obtain ⟨Ds, hDs⟩ := eventually_atTop.mp
    (OAI.HardSphere.Bridge.source_trial_geometry halpha0 hb ht.1)
  refine ⟨max 3 Ds, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro D hD α hα v w hvw y hy z hz c hc hsepY hsepZ
  have hDtwo : 2 < D := lt_of_lt_of_le (by norm_num : (2 : ℝ) < 3)
    ((le_max_left _ _).trans hD)
  have hDpos : 0 < D := by linarith
  have hαpos : 0 < α := by linarith [hs.1.1, hα.1]
  have hrpos : 0 < α/D := div_pos hαpos hDpos
  obtain ⟨hDone, hn, hrone, hsmall, hmesh, hceil, hw0, hw1, hwin,
    hlarge, hdrift, hdrift', hcut, hrelax, hsep⟩ :=
    hDs D ((le_max_right _ _).trans hD) α hαpos hα.2
  obtain ⟨L, hL, hLY, hLZ⟩ := exists_projection_endpoint_distances y z c
  let n : ℕ := ⌈t/(α/D)^2⌉₊
  let a : Time := clampTime (D⁻¹/t)
  let F : Set C(Time, (Fin 3 → ℝ)) :=
    {f | TrialCutoff L n (α/D) (D ^ (1/12 : ℝ)) s.Creg a (closeScale s D/8)
      (WithLp.ofLp (center v)) f ∧ TrialCollision (α/D) (projected L c) f}
  have hF : MeasurableSet F :=
    (OAI.HardSphere.Bridge.trialCutoff_measurable L n (α/D) (D ^ (1/12 : ℝ))
      s.Creg a (closeScale s D/8) (WithLp.ofLp (center v))).inter
      (OAI.HardSphere.Bridge.trialCollision_closed (α/D) (projected L c)).measurableSet
  have hcproj : OAI.HardSphere.PathCutoff.Regular (n+n) (α/D)
      (D ^ (1/12 : ℝ)) s.Creg
      (OAI.HardSphere.Wiener.prefixTime OAI.HardSphere.Bridge.midpointTime a)
      (closeScale s D/8) (projected L c) := by
    simpa only [n, a, meshCount, two_mul, half_clampTime ht.1 ⟨hw0,hw1⟩] using
      projected_regular L s hDpos hαpos ht.1 c hc
  have hsepY' : α/D+2*(closeScale s D/8) <
      OAI.HardSphere.torusDistance L
        (OAI.HardSphere.Bridge.projectPoint L (WithLp.ofLp y)) (projected L c 0 0) := by
    rw [hLY]
    exact hsep.trans hsepY
  have hsepZ' : α/D+2*(closeScale s D/8) <
      OAI.HardSphere.torusDistance L
        (OAI.HardSphere.Bridge.projectPoint L (WithLp.ofLp z)) (projected L c 1 0) := by
    rw [hLZ]
    exact hsep.trans hsepZ
  have hbound := OAI.HardSphere.Bridge.physical_trial_collision (m := 1) hn
    (fun _ => WithLp.ofLp y) (fun _ => WithLp.ofLp z)
    (WithLp.ofLp (center v)) (projected L c) a hL ht.1 hrpos hrone
    (ε := 1) (by norm_num) (by positivity) hCreg.le (inv_pos.mpr hDpos)
    (clampTime_val ⟨hw0,hw1⟩)
    (fun i j hij => False.elim (hij (Subsingleton.elim i j)))
    (fun i j hij => False.elim (hij (Subsingleton.elim i j)))
    hcproj hsmall hmesh hceil hwin hlarge hdrift
    (measurableSet_coordinateCell w) (coordinateCell_mass w).le
    (fun u hu => targetCell_bound hvw hu)
    (fun _ u hu => targetCell_start_bound hvw hy hu)
    (fun _ u hu => targetCell_end_bound hvw hz hu)
    (fun _ => hsepY') (fun _ => hsepZ')
  simp only [Fin.sum_univ_one, Nat.cast_one, inv_one, one_pow] at hbound
  calc
    averagedTrial t y z w (confinedRegular s D α t v ∩ collision (α/D) c) ≤
        averagedTrial t y z w (coordinates ⁻¹' F) :=
      measure_mono (projected_collision_event L s hDpos hαpos ht.1 v c ⟨hw0,hw1⟩)
    _ = ∫⁻ u in coordinateCell w,
        OAI.HardSphere.Bridge.trialKernel t (WithLp.ofLp y) (WithLp.ofLp z) u F
          ∂(MeasureTheory.volume : Measure (Fin 3 → ℝ)) :=
      averagedTrial_coordinates_apply t y z w F hF
    _ = _ := OAI.HardSphere.Bridge.trialCutoffHit_integral n t (α/D)
      (D ^ (1/12 : ℝ)) s.Creg (closeScale s D/8)
      (WithLp.ofLp y) (WithLp.ofLp z) (WithLp.ofLp (center v))
      (measurableSet_coordinateCell w) a (projected L c)
    _ ≤ _ := hbound
    _ ≤ _ := collision_bound_simplify hDone hαpos ht.1 hCreg.le hitConstant_pos.le

end SFLean.Full.W.LNX014
