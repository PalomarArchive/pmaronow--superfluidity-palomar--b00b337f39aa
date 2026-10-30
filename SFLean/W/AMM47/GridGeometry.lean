module

public import SFLean.Full.Thermal.Slab.MarkovNodes

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.AMM47
open SFLean.Full.Thermal.Slab
open SFLean.Full.Defs.Paths (Time)

theorem clampTime_val (a : Time) : clampTime a.val = a := by
  apply Subtype.ext
  change min 1 (max 0 a.val) = a.val
  rw [max_eq_right a.property.1, min_eq_right a.property.2]

theorem continuous_stoppedPath (a : Time) : Continuous (fun z => stoppedPath z a) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : SinglePath × Time => p.1 (clampTime (min p.2.val a.val)))
  unfold clampTime
  fun_prop

theorem stoppedPath_stoppedPath (z : SinglePath) {a b : Time} (hab : a ≤ b) :
    stoppedPath (stoppedPath z b) a = stoppedPath z a := by
  apply ContinuousMap.ext
  intro t
  change z (clampTime (min (clampTime (min t.val a.val)).val b.val)) =
    z (clampTime (min t.val a.val))
  have hmin : min t.val a.val ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min t.property.1 a.property.1, (min_le_left _ _).trans t.property.2⟩
  have hc := clampTime_val (⟨min t.val a.val, hmin⟩ : Time)
  rw [hc]
  change z (clampTime (min (min t.val a.val) b.val)) = z ⟨min t.val a.val, hmin⟩
  rw [min_eq_left ((min_le_right t.val a.val).trans (show a.val ≤ b.val from hab))]
  rw [clampTime_val (⟨min t.val a.val, hmin⟩ : Time)]

theorem pastInfo_mono {a b : Time} (hab : a ≤ b) : pastInfo a ≤ pastInfo b := by
  intro s hs
  obtain ⟨v, hv, rfl⟩ := hs
  refine ⟨(fun z => stoppedPath z a) ⁻¹' v,
    hv.preimage (continuous_stoppedPath a).measurable, ?_⟩
  ext z
  simp only [mem_preimage, stoppedPath_stoppedPath z hab]

theorem pastInfo_le (a : Time) : pastInfo a ≤ (inferInstance : MeasurableSpace SinglePath) :=
  (continuous_stoppedPath a).measurable.comap_le

theorem dyadicIndex_le (m : ℕ) (z : SinglePath) :
    ⌈(2 : ℝ)^m * (firstExitStop z).val⌉₊ ≤ 2^m := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact mul_le_of_le_one_right (by positivity) (firstExitStop z).property.2

def dyadicIndex (m : ℕ) (z : SinglePath) : Fin (2^m + 1) :=
  ⟨⌈(2 : ℝ)^m * (firstExitStop z).val⌉₊, Nat.lt_succ_iff.mpr (dyadicIndex_le m z)⟩

def dyadicTime (m : ℕ) (i : Fin (2^m + 1)) : Time :=
  ⟨(i.val : ℝ) / (2 : ℝ)^m, div_nonneg (by positivity) (by positivity),
    (div_le_one (by positivity)).mpr (by
      have hi : i.val ≤ 2^m := Nat.le_of_lt_succ i.isLt
      exact_mod_cast hi)⟩

theorem gridExitStop_eq (m : ℕ) (z : SinglePath) :
    gridExitStop m z = dyadicTime m (dyadicIndex m z) :=
  clampTime_val (dyadicTime m (dyadicIndex m z))

theorem dyadicTime_mono (m : ℕ) {i j : Fin (2^m + 1)} (h : i ≤ j) :
    dyadicTime m i ≤ dyadicTime m j := by
  change (i.val : ℝ) / (2 : ℝ)^m ≤ (j.val : ℝ) / (2 : ℝ)^m
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem dyadicIndex_le_iff (m : ℕ) (i : Fin (2^m + 1)) (z : SinglePath) :
    dyadicIndex m z ≤ i ↔ firstExitStop z ≤ dyadicTime m i := by
  change ⌈(2 : ℝ)^m * (firstExitStop z).val⌉₊ ≤ i.val ↔
    (firstExitStop z).val ≤ (i.val : ℝ) / (2 : ℝ)^m
  rw [Nat.ceil_le, le_div_iff₀ (by positivity)]
  rw [mul_comm]

theorem dyadic_fiber_past (hadapt : ExitStopAdaptedStatement) (m : ℕ)
    (i : Fin (2^m + 1)) :
    MeasurableSet[pastInfo (dyadicTime m i)] {z | dyadicIndex m z = i} := by
  have hc (j : Fin (2^m + 1)) :
      MeasurableSet[pastInfo (dyadicTime m j)] {z | dyadicIndex m z ≤ j} := by
    simpa only [dyadicIndex_le_iff] using hadapt.2 (dyadicTime m j)
  have hprev : MeasurableSet[pastInfo (dyadicTime m i)]
      (⋃ (j : Fin (2^m + 1)) (_ : j < i), {z | dyadicIndex m z ≤ j}) := by
    apply MeasurableSet.iUnion
    intro j
    apply MeasurableSet.iUnion
    intro hji
    exact pastInfo_mono (dyadicTime_mono m hji.le) _ (hc j)
  have heq : {z | dyadicIndex m z = i} =
      {z | dyadicIndex m z ≤ i} \
        (⋃ (j : Fin (2^m + 1)) (_ : j < i), {z | dyadicIndex m z ≤ j}) := by
    ext z
    simp only [mem_ofPred_eq, mem_sdiff, mem_iUnion]
    constructor
    · intro hz
      refine ⟨hz.le, ?_⟩
      rintro ⟨j, hji, hzj⟩
      exact (not_le_of_gt hji) (hz ▸ hzj)
    · rintro ⟨hz, hn⟩
      exact hz.eq_of_not_lt (fun hlt => hn ⟨dyadicIndex m z, hlt, le_rfl⟩)
  rw [heq]
  exact (hc i).diff hprev

theorem dyadic_fiber_measurable (hadapt : ExitStopAdaptedStatement) (m : ℕ)
    (i : Fin (2^m + 1)) : MeasurableSet {z | dyadicIndex m z = i} :=
  pastInfo_le (dyadicTime m i) _ (dyadic_fiber_past hadapt m i)

end SFLean.Full.W.AMM47
