module

public import SFLean.W.F2SAN005.ExitMeasurable
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Data.Nat.Find

@[expose] public section

noncomputable section
open Classical Set
namespace SFLean.Full.W.AMM11
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab
open SFLean.Full.W.F2SAN005 (clampTime_eq exitTime_mem_time)

theorem exitTime_step (z : SinglePath) (n : ℕ) :
    exitTime z (n+1) = F2SAN005.exitStep
      (z, ⟨exitTime z n, exitTime_mem_time z n⟩) := by
  have heq := clampTime_eq (⟨exitTime z n, exitTime_mem_time z n⟩ : Time)
  simp only [F2SAN005.exitStep, F2SAN005.exitStepSet, exitTime, heq]

theorem exitTime_mono_step (z : SinglePath) (n : ℕ) :
    exitTime z n ≤ exitTime z (n+1) := by
  rw [exitTime_step]
  apply le_csInf (F2SAN005.exitStepSet_nonempty _) 
  intro a ha
  rcases ha with ha | ha
  · exact ha.1
  · exact ha ▸ (exitTime_mem_time z n).2

theorem exitTime_mono (z : SinglePath) : Monotone (exitTime z) :=
  monotone_nat_of_le_succ (exitTime_mono_step z)

theorem before_exit (z : SinglePath) (n : ℕ) (a : ℝ)
    (ha : exitTime z n ≤ a) (ha' : a ≤ 1/2)
    (hn : a < exitTime z (n+1)) :
    ‖z (clampTime a)-z (clampTime (exitTime z n))‖ < 1 := by
  by_contra h
  have heq := clampTime_eq (⟨exitTime z n, exitTime_mem_time z n⟩ : Time)
  have hm : a ∈ F2SAN005.exitStepSet
      (z, ⟨exitTime z n, exitTime_mem_time z n⟩) :=
    Or.inl ⟨ha, ha', by simpa only [heq] using le_of_not_gt h⟩
  have hh := csInf_le (F2SAN005.exitStepSet_compact _).bddBelow hm
  change F2SAN005.exitStep _ ≤ a at hh
  rw [← exitTime_step] at hh
  exact hn.not_ge hh

theorem at_exit (z : SinglePath) (n : ℕ)
    (hn : exitTime z (n+1) ≤ 1/2) :
    ‖z (clampTime (exitTime z (n+1)))-z (clampTime (exitTime z n))‖ ≤ 1 := by
  by_contra h
  have hlarge : 1 < ‖z (clampTime (exitTime z (n+1)))-
      z (clampTime (exitTime z n))‖ := lt_of_not_ge h
  let f : ℝ → ℝ := fun a => ‖z (clampTime a)-z (clampTime (exitTime z n))‖
  have hf : Continuous f := by unfold f clampTime; fun_prop
  have hzero : f (exitTime z n) = 0 := by simp [f]
  obtain ⟨a, ha, heq⟩ := intermediate_value_Ico (exitTime_mono_step z n)
    hf.continuousOn (show (1 : ℝ) ∈ Ico (f (exitTime z n))
      (f (exitTime z (n+1))) by exact ⟨by rw [hzero]; norm_num, hlarge⟩)
  have hh := before_exit z n a ha.1 (ha.2.le.trans hn) ha.2
  exact (heq ▸ hh).false

theorem halfExitCount_last (h : ExitCountFiniteStatement) (z : SinglePath) :
    (1/2 : ℝ) < exitTime z (halfExitCount z+1) ∧
      ∀ k ≤ halfExitCount z, exitTime z k ≤ 1/2 := by
  let S : Set ℕ := {n | (1/2 : ℝ) < exitTime z n}
  have hS : S.Nonempty := h z
  have hpos : 0 < sInf S := by
    by_contra hh
    have hz : sInf S = 0 := by omega
    have hm := Nat.sInf_mem hS
    rw [hz] at hm
    norm_num [S, exitTime] at hm
  have heq : halfExitCount z+1 = sInf S := by
    change sInf S-1+1 = sInf S
    omega
  refine ⟨heq ▸ Nat.sInf_mem hS, ?_⟩
  intro k hk
  have hk' : k < sInf S := by omega
  exact le_of_not_gt (Nat.notMem_of_lt_sInf hk')

theorem half_cover (h : ExitCountFiniteStatement) (z : SinglePath) (a : Time)
    (ha : a.val ≤ 1/2) :
    ∃ k ≤ halfExitCount z,
      ‖z a-z (clampTime (exitTime z k))‖ ≤ 1 := by
  let k := Nat.findGreatest (fun k => exitTime z k ≤ a.val) (halfExitCount z)
  have hk : k ≤ halfExitCount z := Nat.findGreatest_le _
  have hka : exitTime z k ≤ a.val := Nat.findGreatest_spec
    (P := fun k => exitTime z k ≤ a.val) (Nat.zero_le (halfExitCount z))
    (show exitTime z 0 ≤ a.val by simpa [exitTime] using a.property.1)
  have hnext : a.val < exitTime z (k+1) := by
    by_cases he : k = halfExitCount z
    · rw [he]
      exact ha.trans_lt (halfExitCount_last h z).1
    · exact lt_of_not_ge (Nat.findGreatest_is_greatest
        (show k < k+1 by omega) (show k+1 ≤ halfExitCount z by omega))
  refine ⟨k, hk, ?_⟩
  simpa only [clampTime_eq] using (before_exit z k a.val hka ha hnext).le

theorem exit_displacement (h : ExitCountFiniteStatement) (z : SinglePath)
    (k : ℕ) (hk : k ≤ halfExitCount z) :
    ‖z (clampTime (exitTime z k))-z zeroTime‖ ≤ (k : ℝ) := by
  induction k with
  | zero =>
    have heq : clampTime (exitTime z 0) = zeroTime := by
      apply Subtype.ext
      norm_num [exitTime, clampTime, zeroTime]
    simp only [heq, sub_self, norm_zero, Nat.cast_zero, le_refl]
  | succ k ih =>
    have hsmall := (halfExitCount_last h z).2 (k+1) hk
    calc
      _ ≤ ‖z (clampTime (exitTime z (k+1)))-z (clampTime (exitTime z k))‖ +
          ‖z (clampTime (exitTime z k))-z zeroTime‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 1+(k:ℝ) := add_le_add (at_exit z k hsmall) (ih (by omega))
      _ = _ := by push_cast; ring

theorem half_displacement (h : ExitCountFiniteStatement) (z : SinglePath) (a : Time)
    (ha : a.val ≤ 1/2) :
    ‖z a-z zeroTime‖ ≤ (halfExitCount z : ℝ)+1 := by
  obtain ⟨k, hk, hka⟩ := half_cover h z a ha
  calc
    _ ≤ ‖z a-z (clampTime (exitTime z k))‖+
        ‖z (clampTime (exitTime z k))-z zeroTime‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 1+(k:ℝ) := add_le_add hka (exit_displacement h z k hk)
    _ ≤ _ := by exact_mod_cast (show 1+k ≤ halfExitCount z+1 by omega)

end SFLean.Full.W.AMM11
