module

public import SFLean.W.ARW028.DriftAlgebra

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators
namespace SFLean.Full.W.ARW028
open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem path_interval_integrable (w : Path) (a b : ℝ) :
    IntervalIntegrable (fun s => w (clampTime s)) realTimeLaw a b := by
  have hc : Continuous (fun s : ℝ => w (clampTime s)) := by
    unfold clampTime
    fun_prop
  simpa only [realTimeLaw] using hc.intervalIntegrable a b

theorem clamp_coe (s : Time) : clampTime s.val = s := by
  apply Subtype.ext
  simp [clampTime, min_eq_right s.property.2, max_eq_right s.property.1]

theorem segment_zero (u v : Time) (w : Path) : segment u v w zeroTime = w u := by
  change w (segmentTime u v zeroTime) = w u
  congr 1
  apply Subtype.ext
  simp [segmentTime, zeroTime]

theorem segment_one (u v : Time) (w : Path) : segment u v w oneTime = w v := by
  change w (segmentTime u v oneTime) = w v
  congr 1
  apply Subtype.ext
  simp [segmentTime, oneTime]

theorem segment_drift (u r : Time) (c : ℝ) (v h : R3) (w : Path) :
    segment u r (driftPath c v h w) =
      driftPath c (v+u.val • h) ((r.val-u.val) • h) (segment u r w) := by
  ext s i
  simp [SFLean.Full.Area.segment, segmentTime, driftPath, PiLp.add_apply, PiLp.smul_apply]
  ring

theorem segment_average (u v : Time) (w : Path) :
    (v.val-u.val) • pathAverage (segment u v w) =
      ∫ s in u.val..v.val, w (clampTime s) ∂realTimeLaw := by
  have heq : pathAverage (segment u v w) =
      ∫ s in (0 : ℝ)..1, w (clampTime ((v.val-u.val)*s+u.val)) ∂realTimeLaw := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := by simpa using hs
    change w (segmentTime u v (clampTime s)) = _
    congr 1
    have hc : (clampTime s).val = s := by
      simp [clampTime, min_eq_right hs'.2, max_eq_right hs'.1]
    have ht : (v.val-u.val)*s+u.val = (segmentTime u v (clampTime s)).val := by
      simp only [segmentTime, hc]
      ring
    rw [ht, clamp_coe]
  rw [heq]
  simpa only [realTimeLaw, mul_zero, zero_add, mul_one, sub_add_cancel] using
    intervalIntegral.smul_integral_comp_mul_add
      (fun s => w (clampTime s)) (v.val-u.val) u.val (a := 0) (b := 1)

def driftPrimitive (c : ℝ) (v h a : R3) (w : Path) (s : Time) : R3 :=
  driftBoundary c v h a s.val (w s) +
    c • cross3 (∫ r in (0 : ℝ)..s.val, w (clampTime r) ∂realTimeLaw) h

theorem drift_limit (ht : TrapezoidAverageStatement) (w : Path) (hw : converges 0 w)
    (c : ℝ) (v h a : R3) :
    Tendsto (fun m => singleLeftSum m a (driftPath c v h w)) atTop
      (𝓝 (c^2 • singleArea 0 w +
        (driftPrimitive c v h a w oneTime-driftPrimitive c v h a w zeroTime))) := by
  have hc := ((continuous_cross_right h).tendsto (pathAverage w)).comp (ht w).2
  have hl := ((singleArea_tendsto hw).const_smul (c^2)).add_const
    (driftBoundary c v h a 1 (w oneTime)-driftBoundary c v h a 0 (w zeroTime))
  have hf := hl.add (hc.const_smul c)
  have hf' : Tendsto (fun m => singleLeftSum m a (driftPath c v h w)) atTop
      (𝓝 (c^2 • singleArea 0 w +
        (driftBoundary c v h a 1 (w oneTime)-driftBoundary c v h a 0 (w zeroTime)) +
        c • cross3 (pathAverage w) h)) := by
    simpa only [drift_finite, Function.comp_apply] using hf
  have hz : cross3 (0 : R3) h = 0 := by
    ext i
    fin_cases i <;> simp [cross3, crossProduct]
  convert hf' using 1
  simp [driftPrimitive, pathAverage, oneTime, zeroTime, hz]
  abel

theorem drift_area (ht : TrapezoidAverageStatement) (w : Path) (hw : converges 0 w)
    (c : ℝ) (v h a : R3) :
    converges a (driftPath c v h w) ∧
      singleArea a (driftPath c v h w) = c^2 • singleArea 0 w +
        (driftPrimitive c v h a w oneTime-driftPrimitive c v h a w zeroTime) := by
  have hl := drift_limit ht w hw c v h a
  exact ⟨⟨_, hl⟩, singleArea_eq_of_tendsto hl⟩

theorem primitive_segment (u r : Time)
    (c : ℝ) (v h a : R3) (w : Path) :
    driftPrimitive c (v+u.val • h) ((r.val-u.val) • h) a (segment u r w) oneTime -
      driftPrimitive c (v+u.val • h) ((r.val-u.val) • h) a (segment u r w) zeroTime =
      driftPrimitive c v h a w r-driftPrimitive c v h a w u := by
  have hint (s : Time) := path_interval_integrable w 0 s.val
  have hi := intervalIntegral.integral_interval_sub_left (hint r) (hint u)
  have havg := segment_average u r w
  change driftBoundary c (v+u.val • h) ((r.val-u.val) • h) a 1
      (segment u r w oneTime) + c • cross3 (pathAverage (segment u r w)) ((r.val-u.val) • h) -
    (driftBoundary c (v+u.val • h) ((r.val-u.val) • h) a 0 (segment u r w zeroTime) +
      c • cross3 (∫ x in (0 : ℝ)..0, segment u r w (clampTime x) ∂realTimeLaw)
        ((r.val-u.val) • h)) = _
  rw [segment_one, segment_zero, intervalIntegral.integral_same]
  rw [show cross3 (pathAverage (segment u r w)) ((r.val-u.val) • h) =
      cross3 ((r.val-u.val) • pathAverage (segment u r w)) h by
    ext i
    fin_cases i <;> simp [cross3, crossProduct]]
  rw [havg, ← hi]
  unfold driftPrimitive
  ext i
  fin_cases i <;>
    simp [driftBoundary, cross3, crossProduct, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply] <;> ring

end SFLean.Full.W.ARW028
