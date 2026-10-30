module

public import SFLean.Full.Area.PartitionNodes
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Tactic.Module

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace SFLean.Full.W.ARW027

open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem continuous_clampTime : Continuous clampTime := by
  unfold clampTime
  fun_prop

theorem path_intervalIntegrable (w : Path) :
    IntervalIntegrable (fun s => w (clampTime s)) realTimeLaw 0 1 := by
  unfold realTimeLaw
  exact (w.continuous.comp continuous_clampTime).intervalIntegrable 0 1

theorem midpoint_error_le (x y z : R3) {ε : ℝ}
    (hx : ‖x - z‖ ≤ ε) (hy : ‖y - z‖ ≤ ε) :
    ‖(1 / 2 : ℝ) • (x + y) - z‖ ≤ ε := by
  have heq : (1 / 2 : ℝ) • (x + y) - z =
      (1 / 2 : ℝ) • ((x - z) + (y - z)) := by module
  rw [heq, norm_smul]
  norm_num only [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  exact (mul_le_mul_of_nonneg_left (norm_add_le (x - z) (y - z))
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans (by linarith)

def realTrapezoid (n : ℕ) (_hn : 0 < n) (f : ℝ → R3) : R3 :=
  (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
    (1 / 2 : ℝ) • (f ((k : ℝ) / n) + f (((k + 1 : ℕ) : ℝ) / n))

theorem realTrapezoid_error_le (f : ℝ → R3) (hf : Continuous f)
    {n : ℕ} (hn : 0 < n) {ε : ℝ}
    (hosc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |s - t| ≤ (n : ℝ)⁻¹ → ‖f s - f t‖ ≤ ε) :
    ‖realTrapezoid n hn f - ∫ s in (0 : ℝ)..1, f s ∂realTimeLaw‖ ≤ ε := by
  let a : ℕ → ℝ := fun k => (k : ℝ) / n
  let c : ℕ → R3 := fun k => (1 / 2 : ℝ) • (f (a k) + f (a (k + 1)))
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have ha (k : ℕ) : a (k + 1) - a k = (n : ℝ)⁻¹ := by
    simp only [a, Nat.cast_add, Nat.cast_one]
    ring
  have ha_le (k : ℕ) : a k ≤ a (k + 1) := by
    have := inv_nonneg.mpr hnR.le
    linarith [ha k]
  have ha_mem {k : ℕ} (hk : k ≤ n) : a k ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (Nat.cast_nonneg k) hnR.le
    · exact (div_le_one hnR).mpr (by exact_mod_cast hk)
  have hint (k : ℕ) : IntervalIntegrable f realTimeLaw (a k) (a (k + 1)) := by
    unfold realTimeLaw
    exact hf.intervalIntegrable _ _
  have hpart : (∑ k ∈ Finset.range n, ∫ s in a k..a (k + 1), f s ∂realTimeLaw) =
      ∫ s in (0 : ℝ)..1, f s ∂realTimeLaw := by
    simpa only [a, Nat.cast_zero, zero_div, div_self hnR.ne'] using
      (intervalIntegral.sum_integral_adjacent_intervals
        (n := n) (a := a) (fun k _ => hint k))
  have hloc (k : ℕ) (hk : k < n) :
      ‖(n : ℝ)⁻¹ • c k - ∫ s in a k..a (k + 1), f s ∂realTimeLaw‖ ≤
        ε * (n : ℝ)⁻¹ := by
    have hc : IntervalIntegrable (fun _ : ℝ => c k) realTimeLaw (a k) (a (k + 1)) := by
      unfold realTimeLaw
      exact intervalIntegrable_const
    have heq : (n : ℝ)⁻¹ • c k - (∫ s in a k..a (k + 1), f s ∂realTimeLaw) =
        ∫ s in a k..a (k + 1), c k - f s ∂realTimeLaw := by
      rw [intervalIntegral.integral_sub hc (hint k)]
      unfold realTimeLaw
      rw [intervalIntegral.integral_const, ha]
    rw [heq]
    calc
      ‖∫ s in a k..a (k + 1), c k - f s ∂realTimeLaw‖ ≤
          ε * |a (k + 1) - a k| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro s hs
        rw [uIoc_of_le (ha_le k)] at hs
        have hs_mem : s ∈ Icc (0 : ℝ) 1 :=
          ⟨(ha_mem hk.le).1.trans hs.1.le,
            hs.2.trans (ha_mem (Nat.succ_le_of_lt hk)).2⟩
        apply midpoint_error_le
        · apply hosc (a k) (ha_mem hk.le) s hs_mem
          rw [abs_of_nonpos (sub_nonpos.mpr hs.1.le)]
          linarith [ha k, hs.2]
        · apply hosc (a (k + 1)) (ha_mem (Nat.succ_le_of_lt hk)) s hs_mem
          rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
          linarith [ha k, hs.1]
      _ = ε * (n : ℝ)⁻¹ := by rw [ha, abs_of_nonneg (inv_nonneg.mpr hnR.le)]
  change ‖(n : ℝ)⁻¹ • (∑ k ∈ Finset.range n, c k) - _‖ ≤ ε
  rw [Finset.smul_sum, ← hpart, ← Finset.sum_sub_distrib]
  calc
    ‖∑ k ∈ Finset.range n,
        ((n : ℝ)⁻¹ • c k - ∫ s in a k..a (k + 1), f s ∂realTimeLaw)‖ ≤
        ∑ k ∈ Finset.range n,
          ‖(n : ℝ)⁻¹ • c k - ∫ s in a k..a (k + 1), f s ∂realTimeLaw‖ :=
      norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range n, ε * (n : ℝ)⁻¹ :=
      Finset.sum_le_sum (fun k hk => hloc k (Finset.mem_range.mp hk))
    _ = ε := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [mul_left_comm, mul_inv_cancel₀ hnR.ne', mul_one]

theorem realTrapezoid_tendsto_dyadic (f : ℝ → R3) (hf : Continuous f) :
    Tendsto (fun m => realTrapezoid (2 ^ m) (by positivity) f) atTop
      (𝓝 (∫ s in (0 : ℝ)..1, f s ∂realTimeLaw)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn)
    (ε / 2) (by linarith)
  have hmesh : Tendsto (fun m : ℕ => ((2 : ℝ) ^ m)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hmesh.eventually_lt_const hδ)
  refine ⟨M, fun m hm => ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (realTrapezoid_error_le f hf (pow_pos (by norm_num) m) ?_)
    (show ε / 2 < ε by linarith)
  intro s hs t ht hst
  have hsmall : (((2 ^ m : ℕ) : ℝ))⁻¹ < δ := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hM m hm
  simpa only [dist_eq_norm] using
    (hmod s hs t ht (by simpa only [Real.dist_eq] using hst.trans_lt hsmall)).le

theorem clampTime_mesh (m k : ℕ) :
    clampTime ((k : ℝ) / (2 : ℝ) ^ m) = meshTime m k := by
  apply Subtype.ext
  exact max_eq_right (le_min zero_le_one
    (div_nonneg (Nat.cast_nonneg k) (by positivity)))

theorem realTrapezoid_eq (m : ℕ) (w : Path) :
    realTrapezoid (2 ^ m) (by positivity) (fun s => w (clampTime s)) =
      trapezoidAverage m w := by
  unfold realTrapezoid trapezoidAverage
  simp only [Nat.cast_pow, Nat.cast_ofNat, clampTime_mesh]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun k =>
    (1 / 2 : ℝ) • (w (meshTime m k) + w (meshTime m (k + 1)))) (2 ^ m)).symm

theorem TrapezoidAverageStatement_holds : SFLean.Full.Area.TrapezoidAverageStatement := by
  intro w
  refine ⟨path_intervalIntegrable w, ?_⟩
  simpa only [realTrapezoid_eq, pathAverage] using
    realTrapezoid_tendsto_dyadic (fun s => w (clampTime s))
      (w.continuous.comp continuous_clampTime)

end SFLean.Full.W.ARW027
