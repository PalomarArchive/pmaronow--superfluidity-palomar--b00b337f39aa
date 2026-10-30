module

public import SFLean.Full.Torus.SamplingNodes
public import SFLean.Full.Defs.Paths.LiftNodes
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical

namespace SFLean.Full.W.LTX051
open SFLean.Full.Defs.Paths SFLean.Full.Torus

theorem project_distance_le (L : Length) (x y : R3) :
    torusDistance L (project L x) (project L y) ≤ ‖x-y‖ := by
  rw [torusDistance, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro c hc
  apply pow_le_pow_left₀ dist_nonneg
  simpa only [project, dist_eq_norm, ← AddCircle.coe_sub, PiLp.sub_apply] using
    (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples L.val)
      (m := x c-y c))

theorem cell_lift (p : SlabParams) (v : Cell p) (x : Torus (side p))
    (hx : inCell p v x) :
    ∃ y : R3, project (side p) y = x ∧ ‖y-cellCenter p v‖ ≤ 1 := by
  choose u hu hu' using hx
  let y : R3 := WithLp.toLp 2 (fun c => (v c).val+u c)
  refine ⟨y, ?_, ?_⟩
  · funext c
    exact (hu' c).symm
  · rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_one.mpr
    calc
      _ ≤ ∑ _c : Fin 3, (1/4 : ℝ) := by
        apply Finset.sum_le_sum
        intro c hc
        have hu0 := (hu c).1
        have hu1 := (hu c).2
        change ‖((v c).val+u c)-((v c).val : ℝ)‖^2 ≤ 1/4
        rw [Real.norm_eq_abs, sq_abs]
        nlinarith
      _ ≤ 1 := by norm_num

theorem cell_distance_le_one (p : SlabParams) (v : Cell p) (x : Torus (side p))
    (hx : inCell p v x) :
    torusDistance (side p) x (project (side p) (cellCenter p v)) ≤ 1 := by
  obtain ⟨y, hy, hn⟩ := cell_lift p v x hx
  rw [← hy]
  exact (project_distance_le _ _ _).trans hn

theorem increment_le_diameter (p : SlabParams) (ω : RowPath p) (s t : Time) :
    ‖lift p ω s-lift p ω t‖ ≤ diameterOn p ω univ := by
  unfold diameterOn
  apply le_csSup
  · refine ⟨2*‖lift p ω‖, ?_⟩
    rintro d ⟨u, hu, v, hv, rfl⟩
    calc
      ‖lift p ω u-lift p ω v‖ ≤ ‖lift p ω u‖+‖lift p ω v‖ := norm_sub_le _ _
      _ ≤ 2*‖lift p ω‖ := by
        linarith [(lift p ω).norm_coe_le_norm u, (lift p ω).norm_coe_le_norm v]
  · exact ⟨s, Set.mem_univ _, t, Set.mem_univ _, rfl⟩

theorem short_path_local (p : SlabParams) (v : Cell p) (ω : RowPath p)
    (hstart : inCell p v (ω zeroTime)) (hshort : diameterOn p ω univ ≤ 1) :
    confined p v ω ∧
      ∀ t, torusDistance (side p) (ω t) (project (side p) (cellCenter p v)) ≤ 2 := by
  obtain ⟨y, hy, hn⟩ := cell_lift p v (ω zeroTime) hstart
  have hω : isLift (side p) ω (lift p ω) :=
    Classical.epsilon_spec (lift_exists (side p) ω)
  let z : C(Time, R3) :=
    ⟨fun s => lift p ω s-lift p ω zeroTime+y, by fun_prop⟩
  have hz : isLift (side p) ω z := by
    intro s c
    change (((lift p ω s c-lift p ω zeroTime c)+y c : ℝ) : AddCircle (side p).val) = _
    rw [AddCircle.coe_add, AddCircle.coe_sub, hω s c, hω zeroTime c]
    have hyc := congrFun hy c
    change (y c : AddCircle (side p).val) = ω zeroTime c at hyc
    rw [hyc, sub_add_cancel]
  have hzbound (s : Time) : ‖z s-cellCenter p v‖ ≤ 2 := by
    have he : z s-cellCenter p v =
        (lift p ω s-lift p ω zeroTime)+(y-cellCenter p v) := by
      dsimp [z]
      abel
    rw [he]
    have hi := (increment_le_diameter p ω s zeroTime).trans hshort
    exact (norm_add_le _ _).trans (by linarith)
  refine ⟨⟨z, hz, fun s => (hzbound s).trans (by norm_num)⟩, ?_⟩
  intro s
  have he : project (side p) (z s) = ω s := funext (hz s)
  rw [← he]
  exact (project_distance_le _ _ _).trans (hzbound s)

end SFLean.Full.W.LTX051
