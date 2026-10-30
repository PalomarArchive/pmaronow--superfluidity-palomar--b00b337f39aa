module

public import SFLean.W.RESID408.Series
public import Mathlib.Basic.Denumerable

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SFLean.Full.W.RESID408S

/-- Uniform countable-range approximants at a prescribed geometric error. -/
theorem countable_approximation
    {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (f : A → E) (hf : StronglyMeasurable f) :
    ∃ q : ℕ → A → E, (∀ n, Measurable (q n)) ∧
      (∀ n, (Set.range (q n)).Countable) ∧
      ∀ n x, dist (q n x) (f x) < (1 / 2 : ℝ) ^ n := by
  classical
  obtain ⟨s, hs⟩ := hf
  have hex (n : ℕ) (x : A) : ∃ m, dist (s m x) (f x) < (1 / 2 : ℝ) ^ n := by
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.1 (hs x) ((1 / 2 : ℝ) ^ n)
      (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n)
    exact ⟨m, hm m le_rfl⟩
  let q (n : ℕ) (x : A) := s (Nat.find (hex n x)) x
  refine ⟨q, ?_, ?_, ?_⟩
  · intro n
    exact Measurable.find (fun m => (s m).measurable)
      (fun m => measurableSet_lt
        (((s m).stronglyMeasurable.dist ⟨s, hs⟩).measurable) measurable_const) (hex n)
  · intro n
    apply (Set.countable_iUnion (fun m => (s m).finite_range.countable)).mono
    rintro y ⟨x, rfl⟩
    exact Set.mem_iUnion.2 ⟨Nat.find (hex n x), ⟨x, rfl⟩⟩
  · exact fun n x => Nat.find_spec (hex n x)

/-- A strongly measurable map is an absolutely convergent sum of countable-range maps. -/
theorem countable_increment_series
    {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (f : A → E) (hf : StronglyMeasurable f) :
    ∃ d : ℕ → A → E, (∀ n, Measurable (d n)) ∧
      (∀ n, (Set.range (d n)).Countable) ∧
      ∀ x, Summable (fun n => ‖d n x‖) ∧ HasSum (fun n => d n x) (f x) := by
  obtain ⟨q, hqm, hqc, hq⟩ := SFLean.Full.W.RESID408S.countable_approximation f hf
  let d : ℕ → A → E
    | 0 => q 0
    | n + 1 => fun x => q (n + 1) x - q n x
  have hnorm (x : A) : Summable (fun n => ‖d n x‖) := by
    apply (summable_nat_add_iff 1).1
    apply Summable.of_nonneg_of_le (fun n => norm_nonneg _)
      (fun n => ?_) ((summable_geometric_two.mul_left 2))
    calc
      ‖d (n + 1) x‖ ≤ dist (q (n + 1) x) (f x) + dist (q n x) (f x) := by
        simpa [d, dist_eq_norm, norm_sub_rev] using
          norm_sub_le_norm_sub_add_norm_sub (q (n + 1) x) (f x) (q n x)
      _ ≤ (1 / 2 : ℝ) ^ (n + 1) + (1 / 2 : ℝ) ^ n := add_le_add (hq _ _).le (hq _ _).le
      _ ≤ 2 * (1 / 2 : ℝ) ^ n := by
        rw [pow_succ]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
  refine ⟨d, ?_, ?_, fun x => ⟨hnorm x, ?_⟩⟩
  · intro n
    cases n with
    | zero => exact hqm 0
    | succ n => exact ((stronglyMeasurable_iff_measurable_separable.2
        ⟨hqm (n + 1), (hqc (n + 1)).isSeparable⟩).sub
        (stronglyMeasurable_iff_measurable_separable.2
          ⟨hqm n, (hqc n).isSeparable⟩)).measurable
  · intro n
    cases n with
    | zero => exact hqc 0
    | succ n =>
      apply (((hqc (n + 1)).prod (hqc n)).image (fun p : E × E => p.1 - p.2)).mono
      rintro y ⟨x, rfl⟩
      exact ⟨(q (n + 1) x, q n x), ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩, rfl⟩
  · have hlim : Tendsto (fun n => q n x) atTop (𝓝 (f x)) := by
      apply tendsto_iff_dist_tendsto_zero.2
      exact squeeze_zero (fun n => dist_nonneg) (fun n => (hq n x).le)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    have ht : ∀ n, ∑ k ∈ Finset.range (n + 1), d k x = q n x := by
      intro n
      induction n with
      | zero => simp [d]
      | succ n ih => simp [Finset.sum_range_succ, ih, d]
    apply hasSum_of_subseq_of_summable (hnorm x)
      (tendsto_finset_range.comp (tendsto_add_atTop_nat 1))
    simpa only [Function.comp_apply, ht] using hlim

end SFLean.Full.W.RESID408S

