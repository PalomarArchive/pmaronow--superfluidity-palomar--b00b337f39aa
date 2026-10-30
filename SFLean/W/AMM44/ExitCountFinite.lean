module

public import SFLean.W.F2SAN005.ExitMeasurable
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

/-! Finiteness of the greedy unit-ball exits of a continuous path. -/

namespace SFLean.Full.W.AMM44

open Set
open SFLean.Full.Defs.Paths (Time)
open SFLean.Full.Thermal.Slab
open SFLean.Full.W.F2SAN005

/-- Each step is an actual completed unit displacement or the sentinel. -/
theorem exitTime_step_mem (z : SinglePath) (n : ℕ) :
    exitTime z (n + 1) ∈
      {a : ℝ | exitTime z n ≤ a ∧ a ≤ 1 / 2 ∧
        1 ≤ ‖z (clampTime a) - z (clampTime (exitTime z n))‖} ∪ {1} := by
  have hm := (exitStepSet_compact
    (z, ⟨exitTime z n, exitTime_mem_time z n⟩)).sInf_mem
      (exitStepSet_nonempty (z, ⟨exitTime z n, exitTime_mem_time z n⟩))
  have hc := clampTime_eq (⟨exitTime z n, exitTime_mem_time z n⟩ : Time)
  simpa only [exitStepSet, ← hc, exitTime] using hm

/-- A completed exit takes at least a fixed positive time, depending on the path. -/
theorem exitTime_separation (z : SinglePath) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, exitTime z (n + 1) ≤ 1 / 2 →
      exitTime z n + δ ≤ exitTime z (n + 1) := by
  have hu := CompactSpace.uniformContinuous_of_continuous z.continuous
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp hu 1 (by norm_num)
  refine ⟨δ, hδ, ?_⟩
  intro n hn
  rcases exitTime_step_mem z n with hm | hm
  · by_contra hgap
    have hd : dist (clampTime (exitTime z (n + 1)))
        (clampTime (exitTime z n)) < δ := by
      simp only [clampTime, Subtype.dist_eq, Real.dist_eq,
        max_eq_right (exitTime_mem_time z (n + 1)).1,
        min_eq_right (exitTime_mem_time z (n + 1)).2,
        max_eq_right (exitTime_mem_time z n).1,
        min_eq_right (exitTime_mem_time z n).2, abs_of_nonneg (sub_nonneg.mpr hm.1)]
      linarith
    have hd' := hclose hd
    rw [dist_eq_norm] at hd'
    exact (not_lt_of_ge hm.2.2) hd'
  · have hs : exitTime z (n + 1) = 1 := hm
    linarith

theorem ExitCountFiniteStatement_holds : SFLean.Full.Thermal.Slab.ExitCountFiniteStatement := by
  intro z
  obtain ⟨δ, hδ, hsep⟩ := exitTime_separation z
  by_contra hfinite
  push Not at hfinite
  have hlower (n : ℕ) : (n : ℝ) * δ ≤ exitTime z n := by
    induction n with
    | zero => simp [exitTime]
    | succ n ih =>
      have hs := hsep n (hfinite (n + 1))
      rw [Nat.cast_succ]
      nlinarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 / 2 : ℝ) / δ)
  have hlarge : (1 / 2 : ℝ) < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn
  exact (not_lt_of_ge ((hlower n).trans (hfinite n))) hlarge

end SFLean.Full.W.AMM44
