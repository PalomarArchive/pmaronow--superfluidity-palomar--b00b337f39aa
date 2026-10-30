module

public import SFLean.W.AFC.Basic

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.W.AFC05
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab SFLean.Full.Contrib.AFC

theorem diameterOn_smul (a b c : ℝ) (w : SinglePath) :
    diameterOn a b (c • w) = |c| * diameterOn a b w := by
  let F (w : SinglePath) : C(Time × Time, ℝ) :=
    ⟨fun p => ‖w (intervalTime a b p.1) - w (intervalTime a b p.2)‖,
      by unfold intervalTime clampTime; fun_prop⟩
  have h : F (c • w) = |c| • F w := by
    ext p
    change ‖c • w (intervalTime a b p.1) - c • w (intervalTime a b p.2)‖ =
      |c| * ‖w (intervalTime a b p.1) - w (intervalTime a b p.2)‖
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  change ‖F (c • w)‖ = |c| * ‖F w‖
  rw [h, norm_smul, Real.norm_eq_abs, abs_abs]

theorem motion_dilate (u : ℝ) :
    motion u 0 = (motion 2 0).map
      (fun w : SinglePath => (Real.sqrt (2*u)/2) • w) := by
  rw [SFLean.Full.W.AFC.motion_coordinate, SFLean.Full.W.AFC.motion_coordinate,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext f
  apply ContinuousMap.ext
  intro a
  change (0 : R3) + Real.sqrt (2*u) • WithLp.toLp 2 (fun j => f j a) =
    (Real.sqrt (2*u)/2) •
      ((0 : R3) + Real.sqrt (2*2) • WithLp.toLp 2 (fun j => f j a))
  norm_num
  module

theorem mesh_numeric {s : Spatial} {q : Parameters} (h : scaleRanges s q)
    (j : Fin (meshCount q)) :
    radius q ≠ 0 ∧ 0 < q.t ∧ 0 < (meshCount q : ℝ) ∧
    0 ≤ (j : ℝ)/(meshCount q) ∧
    (j : ℝ)/(meshCount q) < ((j : ℝ)+1)/(meshCount q) ∧
    ((j : ℝ)+1)/(meshCount q) ≤ 1 ∧
    delta q * (((j : ℝ)+1)/(meshCount q) - (j : ℝ)/(meshCount q)) =
      q.t/(halfMesh q) := by
  have hr : radius q ≠ 0 := by
    intro hz
    have hm := h.2.1
    simp [halfMesh, hz] at hm
  have hm : 0 < (halfMesh q : ℝ) := by exact_mod_cast h.2.1
  have ht : 0 < q.t := by
    have hp : 0 < q.t/(halfMesh q) :=
      lt_of_lt_of_le (by positivity : 0 < radius q ^ 2/2) h.2.2.1
    exact (div_pos_iff_of_pos_right hm).mp hp
  have hn : 0 < (meshCount q : ℝ) := by
    simp only [meshCount, Nat.cast_mul, Nat.cast_ofNat]
    positivity
  refine ⟨hr, ht, hn, div_nonneg (by positivity) hn.le,
    (div_lt_div_iff_of_pos_right hn).mpr (by linarith), ?_, ?_⟩
  · apply (div_le_one hn).mpr
    have hj : j.val + 1 ≤ meshCount q := j.isLt
    exact_mod_cast hj
  · have hm0 : (halfMesh q : ℝ) ≠ 0 := ne_of_gt hm
    dsimp [delta, meshCount]
    push_cast
    field_simp
    ring

end SFLean.Full.W.AFC05
