module

public import SFLean.W.ACAL25.Cutoffs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
namespace SFLean.Full.W.ACAL25
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Fix2.THM1

theorem removalAngle_mem (g : Geometry) (v : Site) (x : Point) :
    0 ≤ removalAngleV2 g v x ∧ removalAngleV2 g v x ≤ Real.pi/2 := by
  unfold removalAngleV2
  constructor
  · positivity
  · have h : min 1 (max 0 (12*(siteRadius g v x-1/4))) ≤ 1 := min_le_left _ _
    change Real.pi/2 * min 1 (max 0 (12*(siteRadius g v x-1/4))) ≤ Real.pi/2
    nlinarith [Real.pi_pos]

theorem removalAngle_zero (g : Geometry) (v : Site) (x : Point)
    (hx : siteRadius g v x ≤ 1/4) : removalAngleV2 g v x = 0 := by
  change Real.pi/2 * min 1 (max 0 (12*(siteRadius g v x-1/4))) = 0
  rw [max_eq_left (by linarith), min_eq_right (by norm_num), mul_zero]

theorem removalAngle_top (g : Geometry) (v : Site) (x : Point)
    (hx : 1/3 ≤ siteRadius g v x) : removalAngleV2 g v x = Real.pi/2 := by
  change Real.pi/2 * min 1 (max 0 (12*(siteRadius g v x-1/4))) = Real.pi/2
  rw [min_eq_left (le_trans (by linarith : (1 : ℝ) ≤ 12*(siteRadius g v x-1/4))
    (le_max_right _ _)), mul_one]

theorem removalAngle_lipschitz (g : Geometry) (v : Site) :
    LipschitzWith 24 (removalAngleV2 g v) := by
  have hr : LipschitzWith 1 (fun x => siteRadius g v x-1/4) := by
    simpa only [add_zero] using (siteRadius_lipschitz g v).sub (LipschitzWith.const (1/4 : ℝ))
  have hr' : LipschitzWith 12 (fun x => 12*(siteRadius g v x-1/4)) := by
    simpa using lipschitz_const_mul (12 : ℝ) hr
  have hh := lipschitz_const_mul (Real.pi/2) (hr'.const_max 0 |>.const_min 1)
  have hb : (‖Real.pi/2‖₊ * 12 : ℝ≥0) ≤ 24 := by
    apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_mul, coe_nnnorm, NNReal.coe_ofNat, Real.norm_eq_abs,
      abs_of_pos (half_pos Real.pi_pos)]
    nlinarith [Real.pi_lt_four]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact (hh.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hb) dist_nonneg)

theorem removalCos_mem (g : Geometry) (v : Site) (x : Point) :
    0 ≤ Real.cos (removalAngleV2 g v x) ∧ Real.cos (removalAngleV2 g v x) ≤ 1 := by
  have h := removalAngle_mem g v x
  exact ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h.2⟩, Real.cos_le_one _⟩

theorem removalDefect_mem (g : Geometry) (v : Site) (x : Point) :
    0 ≤ 1-Real.sin (removalAngleV2 g v x) ∧ 1-Real.sin (removalAngleV2 g v x) ≤ 1 := by
  have h := removalAngle_mem g v x
  have hn := Real.sin_nonneg_of_nonneg_of_le_pi h.1 (by linarith [Real.pi_pos])
  constructor <;> linarith [Real.sin_le_one (removalAngleV2 g v x)]

theorem removalCos_nonzero (g : Geometry) (v : Site) (x : Point)
    (h : Real.cos (removalAngleV2 g v x) ≠ 0) : siteRadius g v x < 1/3 := by
  by_contra hh
  exact h (by rw [removalAngle_top g v x (le_of_not_gt hh), Real.cos_pi_div_two])

theorem removalDefect_nonzero (g : Geometry) (v : Site) (x : Point)
    (h : 1-Real.sin (removalAngleV2 g v x) ≠ 0) : siteRadius g v x < 1/3 := by
  by_contra hh
  exact h (by rw [removalAngle_top g v x (le_of_not_gt hh), Real.sin_pi_div_two]; ring)

theorem radius_site_unique (g : Geometry) (hg : geometryValid g)
    (v w : Site) (hv : siteValid g v) (hw : siteValid g w) (x : Point)
    (hxv : siteRadius g v x < 1/2) (hxw : siteRadius g w x < 1/2) : v = w :=
  central_site_unique g hg v w hv hw x
    (fun c => (coordinateDistance_le_siteRadius g v x c).trans_lt hxv)
    (fun c => (coordinateDistance_le_siteRadius g w x c).trans_lt hxw)

theorem removalCos_disjoint (g : Geometry) (hg : geometryValid g)
    (v w : Site) (hv : siteValid g v) (hw : siteValid g w) (hne : v ≠ w) (x : Point) :
    Real.cos (removalAngleV2 g v x) = 0 ∨ Real.cos (removalAngleV2 g w x) = 0 := by
  by_contra h
  push Not at h
  exact hne (radius_site_unique g hg v w hv hw x
    ((removalCos_nonzero g v x h.1).trans (by norm_num))
    ((removalCos_nonzero g w x h.2).trans (by norm_num)))

theorem removalDefect_disjoint (g : Geometry) (hg : geometryValid g)
    (v w : Site) (hv : siteValid g v) (hw : siteValid g w) (hne : v ≠ w) (x : Point) :
    1-Real.sin (removalAngleV2 g v x) = 0 ∨ 1-Real.sin (removalAngleV2 g w x) = 0 := by
  by_contra h
  push Not at h
  exact hne (radius_site_unique g hg v w hv hw x
    ((removalDefect_nonzero g v x h.1).trans (by norm_num))
    ((removalDefect_nonzero g w x h.2).trans (by norm_num)))

theorem removalCos_sum_of_near (g : Geometry) (hg : geometryValid g) (A : Finset Site)
    (hA : sitesValid g A) (v : Site) (hv : v ∈ A) (x : Point)
    (hx : siteRadius g v x < 1/2) :
    (∑ w ∈ A, Real.cos (removalAngleV2 g w x)) = Real.cos (removalAngleV2 g v x) := by
  apply Finset.sum_eq_single v
  · intro w hw hwv
    apply Real.cos_pi_div_two ▸ congrArg Real.cos (removalAngle_top g w x ?_)
    by_contra hh
    exact hwv (radius_site_unique g hg w v (hA w hw) (hA v hv) x
      (lt_trans (lt_of_not_ge hh) (by norm_num)) hx)
  · exact fun h => (h hv).elim

theorem removalDefect_sum_of_near (g : Geometry) (hg : geometryValid g) (A : Finset Site)
    (hA : sitesValid g A) (v : Site) (hv : v ∈ A) (x : Point)
    (hx : siteRadius g v x < 1/2) :
    (∑ w ∈ A, (1-Real.sin (removalAngleV2 g w x))) = 1-Real.sin (removalAngleV2 g v x) := by
  apply Finset.sum_eq_single v
  · intro w hw hwv
    have hr : 1/3 ≤ siteRadius g w x := by
      by_contra hh
      exact hwv (radius_site_unique g hg w v (hA w hw) (hA v hv) x
        (lt_trans (lt_of_not_ge hh) (by norm_num)) hx)
    rw [removalAngle_top g w x hr, Real.sin_pi_div_two, sub_self]
  · exact fun h => (h hv).elim

end SFLean.Full.W.ACAL25
