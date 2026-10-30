module

public import SFLean.Full.Area.SeriesNodes
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ARW046

open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem meshTime_value (m k : ℕ) (hk : k ≤ 2 ^ m) :
    (meshTime m k).val = (k : ℝ) / (2 : ℝ) ^ m := by
  have hk' : (k : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hk
  exact min_eq_right ((div_le_one (by positivity)).2 hk')

theorem tent_at_even (n : ℕ) (j : Fin (2 ^ n)) (q : ℕ) :
    max (0 : ℝ) (1 - |2 * (q : ℝ) - (2 * (j : ℝ) + 1)|) = 0 := by
  apply max_eq_left
  rcases le_or_gt q j.val with hq | hq
  · have hq' : (q : ℝ) ≤ (j : ℝ) := by exact_mod_cast hq
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hq' : (j : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hq
    rw [abs_of_nonneg (by linarith)]
    linarith

theorem tent_dyadic_zero (m n k : ℕ) (hmn : m ≤ n) (j : Fin (2 ^ n)) :
    tent n j ((k : ℝ) / (2 : ℝ) ^ m) = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hp : (2 : ℝ) ^ (m + d + 1) * ((k : ℝ) / (2 : ℝ) ^ m) =
      2 * ((2 ^ d * k : ℕ) : ℝ) := by
    rw [show m + d + 1 = m + (d + 1) by omega, pow_add, pow_succ]
    push_cast
    field_simp
  simpa only [tent, hp] using tent_at_even (m + d) j (2 ^ d * k)

theorem level_meshTime_zero (m n k : ℕ) (hmn : m ≤ n) (hk : k ≤ 2 ^ m)
    (ω : Noise) : level n ω (meshTime m k) = 0 := by
  have ht (j : Fin (2 ^ n)) : tent n j (meshTime m k).val = 0 := by
    rw [meshTime_value m k hk]
    exact tent_dyadic_zero m n k hmn j
  simp [level, tentMap, ht]

theorem wienerPath_meshTime (ω : Noise) (hω : Summable (fun n => level n ω))
    (m k : ℕ) (hk : k ≤ 2 ^ m) :
    wienerPath ω (meshTime m k) =
      (meshTime m k).val * ω (.inl ()) +
        ∑ n ∈ Finset.range m, level n ω (meshTime m k) := by
  simp only [wienerPath, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    timeMap, ContinuousMap.coe_mk, smul_eq_mul]
  rw [← ContinuousMap.tsum_apply hω, mul_comm (ω (.inl ()))]
  congr 1
  exact tsum_eq_sum fun n hn =>
    level_meshTime_zero m n k (by simpa using hn) hk ω

theorem seriesPath_meshTime (ξ : Noise3) (hξ : ∀ i, Summable (fun n => level n (ξ i)))
    (m k : ℕ) (hk : k ≤ 2 ^ m) :
    seriesPath ξ (meshTime m k) =
      (meshTime m k).val • coefficient ξ (.inl ()) +
        ∑ n ∈ Finset.range m, vectorLevel n ξ (meshTime m k) := by
  apply PiLp.ext
  intro i
  have heval : (∑ n ∈ Finset.range m, vectorLevel n ξ (meshTime m k)) i =
      ∑ n ∈ Finset.range m, level n (ξ i) (meshTime m k) := by
    change (PiLp.projₗ 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i)
      (∑ n ∈ Finset.range m, vectorLevel n ξ (meshTime m k)) = _
    rw [map_sum]
    rfl
  simpa only [seriesPath, ContinuousMap.coe_mk, PiLp.toLp_apply, PiLp.add_apply,
    PiLp.smul_apply, coefficient, heval, smul_eq_mul] using
    wienerPath_meshTime (ξ i) (hξ i) m k hk

theorem ae_coordinate_summable (hseries : GaussianSeriesStatement) :
    ∀ᵐ ξ ∂noise3Law, ∀ i, Summable (fun n => level n (ξ i)) := by
  have : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  apply ae_all_iff.2
  intro i
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin 3 => noiseLaw) (i := i)).eventually
    hseries.2.1

theorem SeriesGridStatement_holds : SFLean.Full.Area.SeriesGridStatement := by
  intro hseries
  filter_upwards [ae_coordinate_summable hseries] with ξ hξ
  intro m k
  exact seriesPath_meshTime ξ hξ m k.val (Nat.lt_succ_iff.mp k.isLt)

end SFLean.Full.W.ARW046
