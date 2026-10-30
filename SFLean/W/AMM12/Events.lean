module

public import SFLean.Full.Contrib.AMM12.FreeBridge
public import SFLean.W.F2SAN005.ExitMeasurable

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.AMM12
open SFLean.Full.Thermal.Slab SFLean.Full.Defs.Paths
open SFLean.Full.Contrib.AMM12

theorem clampTime_le_half {a : ℝ} (ha : a ≤ 1/2) :
    (clampTime a).val ≤ 1/2 := by
  exact (min_le_right _ _).trans (max_le (by norm_num) ha)

theorem exitTime_eq_of_firstHalf {w z : SinglePath}
    (h : ∀ a : Time, a.val ≤ 1/2 → w a = z a) (n : ℕ) :
    exitTime w n = exitTime z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [exitTime, ih]
    congr 1
    ext a
    simp only [mem_union, mem_ofPred_eq, mem_singleton_iff]
    by_cases ha : exitTime z n ≤ a ∧ a ≤ 1/2
    · rw [h (clampTime a) (clampTime_le_half ha.2),
        h (clampTime (exitTime z n)) (clampTime_le_half (ha.1.trans ha.2))]
    · tauto

theorem halfExitCount_eq_of_firstHalf {w z : SinglePath}
    (h : ∀ a : Time, a.val ≤ 1/2 → w a = z a) :
    halfExitCount w = halfExitCount z := by
  unfold halfExitCount
  simp only [exitTime_eq_of_firstHalf h]

theorem exitTime_translate (v : R3) (w : SinglePath) (n : ℕ) :
    exitTime (translatePath v w) n = exitTime w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [exitTime]
    rw [ih]
    simp only [translatePath, ContinuousMap.coe_mk, add_sub_add_left_eq_sub]

theorem halfExitCount_translate (v : R3) (w : SinglePath) :
    halfExitCount (translatePath v w) = halfExitCount w := by
  unfold halfExitCount
  simp only [exitTime_translate]

theorem halfExitTail_firstHalfEvent (k : ℕ) :
    FirstHalfEvent {w | k ≤ halfExitCount w} := by
  refine ⟨measurableSet_le measurable_const F2SAN005.measurable_halfExitCount, ?_, ?_⟩
  · intro w z h
    simp only [mem_ofPred_eq, halfExitCount_eq_of_firstHalf h]
  · intro v w
    simp only [mem_ofPred_eq, halfExitCount_translate]

def halfThreshold (n : ℕ) : ℕ := (n+1)/2

theorem halfThreshold_le_of_sum {a b n : ℕ} (h : a+b = n) :
    halfThreshold n ≤ a ∨ halfThreshold n ≤ b := by
  unfold halfThreshold
  omega

theorem le_twice_halfThreshold (n : ℕ) : n ≤ 2*halfThreshold n := by
  unfold halfThreshold
  omega

theorem square_le_halfThreshold (n : ℕ) :
    (n:ℝ)^2 ≤ 4*(halfThreshold n:ℝ)^2 := by
  have h : (n:ℝ) ≤ 2*(halfThreshold n:ℝ) := by
    exact_mod_cast le_twice_halfThreshold n
  nlinarith [sq_nonneg ((2:ℝ)*halfThreshold n - n)]

theorem exitBin_subset_halfTails (s : Spatial) (j : KernelJob) :
    {w : Path 1 | pathEvent s j.q j.E (particle w 0) ∧
      exitCount (particle w 0) = j.n ∧ 0 < visitsTo j.q.geometry j.A (particle w 0)} ⊆
    {w | halfThreshold j.n ≤ halfExitCount (particle w 0)} ∪
      {w | halfThreshold j.n ≤ halfExitCount (reversed (particle w 0))} := by
  intro w hw
  exact halfThreshold_le_of_sum hw.2.1

theorem unmarkedKernel_le_halfTails (s : Spatial) (j : KernelJob) :
    unmarkedKernel s j ≤
      freeBridge j.q.geometry 1 (delta j.q) (fun _ => j.y) (fun _ => j.z)
        {w | halfThreshold j.n ≤ halfExitCount (particle w 0)} +
      freeBridge j.q.geometry 1 (delta j.q) (fun _ => j.y) (fun _ => j.z)
        {w | halfThreshold j.n ≤ halfExitCount (reversed (particle w 0))} := by
  exact (measure_mono (exitBin_subset_halfTails s j)).trans (measure_union_le _ _)

end SFLean.Full.W.AMM12
