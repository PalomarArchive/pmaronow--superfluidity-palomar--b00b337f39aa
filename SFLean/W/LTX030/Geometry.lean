module

public import SFLean.Full.Torus.InsertionNodes
public import SFLean.Full.Defs.Paths.LiftNodes
public import OAI.Analysis.HardSphere.Geometry.CenteredCircleLift

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.LTX030

open SFLean.Full.Defs.Paths SFLean.Full.Torus

theorem radius_pos (p : SlabParams) (hs : standing p) : 0 < r p := by
  have hα : 0 < p.α := by
    have hbase := hs.1.1
    have hlow := hs.2.2.2.2.1.1
    linarith
  exact div_pos hα (by linarith [hs.2.2.2.1])

theorem mesh_count_pos (p : SlabParams) (hs : standing p) : 0 < Torus.mt p := by
  unfold Torus.mt
  exact Nat.ceil_pos.mpr (div_pos p.t.property (sq_pos_of_pos (radius_pos p hs)))

theorem torus_triangle (L : Length) (x y z : Torus L) :
    torusDistance L x z ≤ torusDistance L x y + torusDistance L y z :=
  OAI.HardSphere.torusDistance_triangle' L x y z

theorem torus_comm (L : Length) (x y : Torus L) :
    torusDistance L x y = torusDistance L y x := by
  simp only [torusDistance, dist_comm]

theorem project_distance_le (L : Length) (x y : R3) :
    torusDistance L (project L x) (project L y) ≤ ‖x-y‖ := by
  apply (Real.sqrt_le_iff).2
  refine ⟨norm_nonneg _, ?_⟩
  rw [EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro c _
  have h : dist (project L x c) (project L y c) ≤ |x c-y c| := by
    rw [dist_eq_norm]
    change ‖(x c : AddCircle L.val) - (y c : AddCircle L.val)‖ ≤ |x c-y c|
    rw [← AddCircle.coe_sub]
    exact QuotientAddGroup.norm_mk_le_norm
  simpa only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply] using
    pow_le_pow_left₀ dist_nonneg h 2

theorem lift_distance_le (p : SlabParams) (ω : RowPath p) (s u : Time) :
    torusDistance (side p) (ω s) (ω u) ≤ ‖lift p ω s-lift p ω u‖ := by
  have hl : isLift (side p) ω (lift p ω) :=
    Classical.epsilon_spec (lift_exists (side p) ω)
  have he (v : Time) : project (side p) (lift p ω v) = ω v := funext (hl v)
  simpa only [he] using project_distance_le (side p) (lift p ω s) (lift p ω u)

theorem diameter_bound (p : SlabParams) (ω : RowPath p) (A : Set Time)
    (s u : Time) (hs : s ∈ A) (hu : u ∈ A) :
    ‖lift p ω s-lift p ω u‖ ≤ diameterOn p ω A := by
  apply le_csSup
  · obtain ⟨C, hC⟩ := (isCompact_range (show Continuous (fun s => ‖lift p ω s‖) by
      fun_prop)).bddAbove
    refine ⟨2*C, ?_⟩
    rintro d ⟨v, _, w, _, rfl⟩
    exact (norm_sub_le _ _).trans (by linarith [hC (mem_range_self v), hC (mem_range_self w)])
  · exact ⟨s, hs, u, hu, rfl⟩

def intervalStart (p : SlabParams) (q : ℕ) (hq : q < Torus.mt p) : Time :=
  ⟨(q : ℝ)/(2*(Torus.mt p : ℝ)), by positivity, by
    have hn : (0 : ℝ) < Torus.mt p := by exact_mod_cast (Nat.zero_lt_of_lt hq)
    have hq' : (q : ℝ) < Torus.mt p := by exact_mod_cast hq
    apply (div_le_one (by positivity)).2
    linarith⟩

theorem intervalStart_mem (p : SlabParams) (q : ℕ) (hq : q < Torus.mt p) :
    intervalStart p q hq ∈ meshWindow p q := by
  refine ⟨le_rfl, ?_⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast (Nat.le_succ q)) (by positivity)

theorem oscillation_distance (p : SlabParams) (hs : standing p)
    (ω : RowPath p) (q : ℕ) (hω : oscillation p ω q ≤ D p ^ (1/12 : ℝ))
    (s u : Time) (hs' : s ∈ meshWindow p q) (hu : u ∈ meshWindow p q) :
    torusDistance (side p) (ω s) (ω u) ≤ r p * D p ^ (1/12 : ℝ) := by
  apply (lift_distance_le p ω s u).trans
  apply (diameter_bound p ω (meshWindow p q) s u hs' hu).trans
  have h := (div_le_iff₀ (radius_pos p hs)).1 hω
  simpa only [mul_comm] using h

def positionBall (p : SlabParams) (s : Time) (x : Torus (side p)) (R : ℝ) :
    Set (RowPath p) := {ω | torusDistance (side p) (ω s) x ≤ R}

theorem positionBall_measurable (p : SlabParams) (s : Time)
    (x : Torus (side p)) (R : ℝ) : MeasurableSet (positionBall p s x R) := by
  apply IsClosed.measurableSet
  apply isClosed_le _ continuous_const
  unfold torusDistance
  fun_prop

theorem collision_subset_positionBall (p : SlabParams) (hs : standing p)
    (E : Exposed p) (i j k l : Row p) (η : RowPath p) (hη : η ∈ permitted p E k l)
    (q : ℕ) (hq : q < Torus.mt p) :
    {ω | ω ∈ widened p E i j ∧ collidesOn p η ω (meshWindow p q)} ⊆
      positionBall p (intervalStart p q hq) (η (intervalStart p q hq))
        (r p * (1+2*D p ^ (1/12 : ℝ))) := by
  rintro ω ⟨hω, s, hs', hhit⟩
  let u := intervalStart p q hq
  have hu : u ∈ meshWindow p q := intervalStart_mem p q hq
  have hω' := oscillation_distance p hs ω q
    (hω.1.2.2.1 q (Finset.mem_range.mpr hq)) u s hu hs'
  have hη' := oscillation_distance p hs η q
    (hη.1.2.2.1 q (Finset.mem_range.mpr hq)) s u hs' hu
  have h₁ := torus_triangle (side p) (ω u) (ω s) (η u)
  have h₂ := torus_triangle (side p) (ω s) (η s) (η u)
  change torusDistance (side p) (ω u) (η u) ≤ _
  nlinarith

end SFLean.Full.W.LTX030
