module

public import SFLean.W.RESID408.Series

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace SFLean.Full.W.FRONT07S

/-- A strongly measurable map has countable-range approximations with a fixed rate. -/
theorem exists_fast_countable_approx
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {f : α → E} (hf : StronglyMeasurable f) :
    ∃ u : ℕ → α → E,
      (∀ n, StronglyMeasurable (u n) ∧ (Set.range (u n)).Countable) ∧
      ∀ n x, dist (u n x) (f x) < (1 / 2 : ℝ) ^ n := by
  classical
  borelize E
  have hex (n : ℕ) (x : α) :
      ∃ k, dist (hf.approx k x) (f x) < (1 / 2 : ℝ) ^ n := by
    have h := (Metric.tendsto_atTop.1 (hf.tendsto_approx x))
      ((1 / 2 : ℝ) ^ n) (pow_pos (by norm_num) n)
    obtain ⟨k, hk⟩ := h
    exact ⟨k, hk k le_rfl⟩
  let u : ℕ → α → E := fun n x => hf.approx (Nat.find (hex n x)) x
  refine ⟨u, ?_, fun n x => Nat.find_spec (hex n x)⟩
  intro n
  have hm : Measurable (u n) := by
    apply Measurable.find (fun k => (hf.approx k).measurable)
    · intro k
      simpa only [dist_eq_norm, Pi.sub_apply] using
        measurableSet_lt (((hf.approx k).stronglyMeasurable.sub hf).norm.measurable)
          (measurable_const (a := (1 / 2 : ℝ) ^ n))
  have hr : (Set.range (u n)).Countable := by
    apply (Set.countable_iUnion (fun k => (hf.approx k).finite_range.countable)).mono
    rintro _ ⟨x, rfl⟩
    exact Set.mem_iUnion.2 ⟨Nat.find (hex n x), ⟨x, rfl⟩⟩
  exact ⟨stronglyMeasurable_iff_measurable_separable.2 ⟨hm, hr.isSeparable⟩, hr⟩

/-- Fast approximation makes the successive differences absolutely summable. -/
theorem summable_norm_increments
    {E : Type*} [NormedAddCommGroup E] (u : ℕ → E) (v : E)
    (hu : ∀ n, dist (u n) v < (1 / 2 : ℝ) ^ n) :
    Summable (fun n => ‖u (n + 1) - u n‖) := by
  have he : Summable (fun n => ‖u n - v‖) := by
    exact Summable.of_nonneg_of_le (fun n => norm_nonneg _)
      (fun n => by simpa only [dist_eq_norm] using (hu n).le)
      (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  have he' : Summable (fun n => ‖u (n + 1) - v‖) :=
    (summable_nat_add_iff 1).2 he
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _ (he'.add he)
  intro n
  calc
    ‖u (n + 1) - u n‖ = ‖(u (n + 1) - v) - (u n - v)‖ := by congr 1; abel
    _ ≤ ‖u (n + 1) - v‖ + ‖u n - v‖ := norm_sub_le _ _

/-- The absolutely summable differences have their expected telescoping sum. -/
theorem tsum_increments
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (u : ℕ → E) (v : E)
    (hu : ∀ n, dist (u n) v < (1 / 2 : ℝ) ^ n) :
    (∑' n, (u (n + 1) - u n)) = v - u 0 := by
  have ht : Tendsto u atTop (𝓝 v) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun n => dist_nonneg) (fun n => (hu n).le)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hs := summable_norm_increments u v hu
  apply HasSum.tsum_eq
  rw [hasSum_iff_tendsto_nat_of_summable_norm hs]
  simpa only [Finset.sum_range_sub] using ht.sub_const (u 0)

end SFLean.Full.W.FRONT07S
