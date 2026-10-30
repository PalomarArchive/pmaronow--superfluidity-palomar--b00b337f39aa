module

public import SFLean.Full.Contrib.AMM14.Geometry
public import SFLean.W.F2SAN005.ExitMeasurable
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.AMM14
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab

theorem exit_step_eq (w : SinglePath) (n : ℕ) :
    F2SAN005.exitStep (w, ⟨exitTime w n, F2SAN005.exitTime_mem_time w n⟩) =
      exitTime w (n+1) := by
  simp only [F2SAN005.exitStep, F2SAN005.exitStepSet, exitTime,
    F2SAN005.clampTime_eq (⟨exitTime w n, F2SAN005.exitTime_mem_time w n⟩ : Time)]

theorem exit_step_monotone (w : SinglePath) (n : ℕ) :
    exitTime w n ≤ exitTime w (n+1) := by
  apply le_csInf
  · exact ⟨1, Or.inr rfl⟩
  · intro a ha
    rcases ha with ha | ha
    · exact ha.1
    · rw [mem_singleton_iff.mp ha]
      exact (F2SAN005.exitTime_mem_time w n).2

theorem exit_completed_jump (w : SinglePath) (n : ℕ)
    (hn : exitTime w (n+1) ≤ 1/2) :
    1 ≤ ‖w (clampTime (exitTime w (n+1)))-w (clampTime (exitTime w n))‖ := by
  let p : SinglePath × Time := (w, ⟨exitTime w n, F2SAN005.exitTime_mem_time w n⟩)
  have hm := (F2SAN005.exitStepSet_compact p).sInf_mem
    (F2SAN005.exitStepSet_nonempty p)
  change F2SAN005.exitStep p ∈ F2SAN005.exitStepSet p at hm
  have he : F2SAN005.exitStep p = exitTime w (n+1) := exit_step_eq w n
  rw [he] at hm
  rcases hm with hm | hm
  · simpa only [p,
      F2SAN005.clampTime_eq (⟨exitTime w n, F2SAN005.exitTime_mem_time w n⟩ : Time)]
      using hm.2.2
  · have : exitTime w (n+1) = 1 := hm
    linarith

theorem exit_index_exists (w : SinglePath) :
    ∃ n : ℕ, (1/2:ℝ) < exitTime w n := by
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous w.continuous) 1 (by norm_num)
  have hsep (n : ℕ) (hn : exitTime w (n+1) ≤ 1/2) :
      δ ≤ exitTime w (n+1)-exitTime w n := by
    by_contra! hsmall
    have hmono := exit_step_monotone w n
    have ht : dist (clampTime (exitTime w (n+1))) (clampTime (exitTime w n)) < δ := by
      have h₁ := F2SAN005.clampTime_eq
        (⟨exitTime w (n+1), F2SAN005.exitTime_mem_time w (n+1)⟩ : Time)
      have h₀ := F2SAN005.clampTime_eq
        (⟨exitTime w n, F2SAN005.exitTime_mem_time w n⟩ : Time)
      rw [h₁, h₀, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hmono)]
      exact hsmall
    have hh := hmod ht
    rw [dist_eq_norm] at hh
    exact (exit_completed_jump w n hn).not_gt hh
  have hlower (n : ℕ) (hn : exitTime w n ≤ 1/2) : δ*(n:ℝ) ≤ exitTime w n := by
    induction n with
    | zero => simp [exitTime]
    | succ n ih =>
      have hm := exit_step_monotone w n
      have hprev := ih (hm.trans hn)
      have hgap := hsep n hn
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((1/2:ℝ)/δ)
  refine ⟨n, ?_⟩
  by_contra! h
  have hh := hlower n h
  have hn' := (div_lt_iff₀ hδ).mp hn
  nlinarith

theorem unit_before_next_exit (w : SinglePath) (n : ℕ) (a : ℝ)
    (ha : exitTime w n ≤ a) (ha1 : a ≤ 1/2) (han : a ≤ exitTime w (n+1)) :
    ‖w (clampTime a)-w (clampTime (exitTime w n))‖ ≤ 1 := by
  let f : ℝ → ℝ := fun b => ‖w (clampTime b)-w (clampTime (exitTime w n))‖
  have hf : Continuous f := by unfold f clampTime; fun_prop
  have hf0 : f (exitTime w n) = 0 := by simp [f]
  by_contra! hbig
  obtain ⟨b, hb, hfb⟩ := intermediate_value_Icc ha hf.continuousOn
    (show (1:ℝ) ∈ Icc (f (exitTime w n)) (f a) by rw [hf0]; exact ⟨by norm_num, hbig.le⟩)
  have hba : b < a := by
    apply lt_of_le_of_ne hb.2
    intro he
    rw [he] at hfb
    exact hbig.ne' hfb
  have hmem : b ∈ {a : ℝ | exitTime w n ≤ a ∧ a ≤ 1/2 ∧
      1 ≤ ‖w (clampTime a)-w (clampTime (exitTime w n))‖} ∪ {1} :=
    Or.inl ⟨hb.1, hb.2.trans ha1, hfb.ge⟩
  have hbdd : BddBelow ({a : ℝ | exitTime w n ≤ a ∧ a ≤ 1/2 ∧
      1 ≤ ‖w (clampTime a)-w (clampTime (exitTime w n))‖} ∪ {1}) := by
    refine ⟨0, ?_⟩
    intro b hb
    rcases hb with hb | hb
    · exact (F2SAN005.exitTime_mem_time w n).1.trans hb.1
    · rw [mem_singleton_iff.mp hb]
      norm_num
  have hnext : exitTime w (n+1) ≤ b := csInf_le hbdd hmem
  linarith

theorem exit_location_bound (w : SinglePath) (n : ℕ) (hn : exitTime w n ≤ 1/2) :
    ‖w (clampTime (exitTime w n))-w zeroTime‖ ≤ (n:ℝ) := by
  induction n with
  | zero =>
    have he : clampTime 0 = zeroTime := by apply Subtype.ext; norm_num [clampTime, zeroTime]
    simp only [exitTime, he, sub_self, norm_zero, Nat.cast_zero, le_refl]
  | succ n ih =>
    have hm := exit_step_monotone w n
    have hp := ih (hm.trans hn)
    have hs := unit_before_next_exit w n (exitTime w (n+1)) hm hn le_rfl
    have ht := norm_sub_le_norm_sub_add_norm_sub (w (clampTime (exitTime w (n+1))))
      (w (clampTime (exitTime w n))) (w zeroTime)
    push_cast
    linarith

theorem first_half_radius (w : SinglePath) (a : Time) (ha : a.val ≤ 1/2) :
    ‖w a-w zeroTime‖ ≤ (halfExitCount w:ℝ)+1 := by
  let S : Set ℕ := {n | a.val < exitTime w n}
  have hS : S.Nonempty := by
    obtain ⟨n, hn⟩ := exit_index_exists w
    exact ⟨n, ha.trans_lt hn⟩
  have hmin : a.val < exitTime w (sInf S) := Nat.sInf_mem hS
  have hpos : 0 < sInf S := by
    by_contra! h
    have hz : sInf S = 0 := Nat.eq_zero_of_le_zero h
    rw [hz, exitTime] at hmin
    linarith [a.property.1]
  let n := sInf S-1
  have hn : n+1 = sInf S := by dsimp [n]; omega
  have hprev : exitTime w n ≤ a.val := by
    have hnot : n ∉ S := Nat.notMem_of_lt_sInf (by omega)
    exact le_of_not_gt hnot
  have hstop : sInf {n : ℕ | (1/2:ℝ) < exitTime w n} ∈ S := by
    exact ha.trans_lt (Nat.sInf_mem (exit_index_exists w))
  have hncount : n ≤ halfExitCount w := by
    have hle := Nat.sInf_le hstop
    unfold halfExitCount
    dsimp [n]
    omega
  have hp := exit_location_bound w n (hprev.trans ha)
  have hs := unit_before_next_exit w n a.val hprev ha (by rw [hn]; exact hmin.le)
  rw [F2SAN005.clampTime_eq a] at hs
  have ht := norm_sub_le_norm_sub_add_norm_sub (w a)
    (w (clampTime (exitTime w n))) (w zeroTime)
  have hncast : (n:ℝ) ≤ halfExitCount w := by exact_mod_cast hncount
  linarith

def middleTime : Time := ⟨1/2, by norm_num, by norm_num⟩
def backTime (a : Time) : Time :=
  ⟨1-a.val, by linarith [a.property.2], by linarith [a.property.1]⟩

theorem reversed_at_backTime (w : SinglePath) (a : Time) :
    reversed w (backTime a) = w a := by
  change w (clampTime (1-(1-a.val))) = w a
  rw [show 1-(1-a.val) = a.val by ring, F2SAN005.clampTime_eq a]

theorem reversed_at_middle (w : SinglePath) : reversed w middleTime = w middleTime := by
  have he : backTime middleTime = middleTime := by apply Subtype.ext; norm_num [backTime, middleTime]
  simpa only [he] using reversed_at_backTime w middleTime

theorem first_half_diameter (w : SinglePath) (a b : Time)
    (ha : a.val ≤ 1/2) (hb : b.val ≤ 1/2) :
    ‖w a-w b‖ ≤ 2*(halfExitCount w:ℝ)+2 := by
  have h₁ := first_half_radius w a ha
  have h₂ := first_half_radius w b hb
  have ht := norm_sub_le_norm_sub_add_norm_sub (w a) (w zeroTime) (w b)
  rw [norm_sub_rev (w zeroTime)] at ht
  linarith

theorem cross_half_diameter (w : SinglePath) (a b : Time)
    (ha : a.val ≤ 1/2) (hb : 1/2 ≤ b.val) :
    ‖w a-w b‖ ≤ 2*(exitCount w:ℝ)+4 := by
  have h₁ := first_half_diameter w a middleTime ha (by exact le_rfl)
  have h₂ := first_half_diameter (reversed w) (backTime b) middleTime
    (by change 1-b.val ≤ 1/2; linarith) (by exact le_rfl)
  rw [reversed_at_backTime, reversed_at_middle] at h₂
  have ht := norm_sub_le_norm_sub_add_norm_sub (w a) (w middleTime) (w b)
  rw [norm_sub_rev (w middleTime)] at ht
  unfold exitCount
  push_cast
  linarith

theorem ExitDiameterStatement_holds : SFLean.Full.Contrib.AMM14.ExitDiameterStatement := by
  intro w a b
  by_cases ha : a.val ≤ 1/2
  · by_cases hb : b.val ≤ 1/2
    · have hh := first_half_diameter w a b ha hb
      have hzero : 0 ≤ (halfExitCount (reversed w):ℝ) := Nat.cast_nonneg _
      unfold exitCount
      push_cast
      linarith
    · exact cross_half_diameter w a b ha (le_of_not_ge hb)
  · by_cases hb : b.val ≤ 1/2
    · rw [norm_sub_rev]
      exact cross_half_diameter w b a hb (le_of_not_ge ha)
    · have hh := first_half_diameter (reversed w) (backTime a) (backTime b)
        (by change 1-a.val ≤ 1/2; linarith) (by change 1-b.val ≤ 1/2; linarith)
      rw [reversed_at_backTime, reversed_at_backTime] at hh
      have hzero : 0 ≤ (halfExitCount w:ℝ) := Nat.cast_nonneg _
      unfold exitCount
      push_cast
      linarith

end SFLean.Full.W.AMM14
