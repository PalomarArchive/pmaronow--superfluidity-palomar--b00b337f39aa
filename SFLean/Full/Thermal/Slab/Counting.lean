module

public import SFLean.Full.Thermal.Slab.TrajectoryTests

@[expose] public section

/-! Finite double counting and positivity for the marked trajectory statistic. -/
noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Thermal.Slab

def markedCount (s : Spatial) (q : Parameters) (E : Event) (v : Site) (x : Path q.N) : ℕ :=
  (Finset.univ.filter fun i => visits q.geometry v (particle x i) ∧
    pathEvent s q E (particle x i)).card

theorem markedStatistic_eq (s : Spatial) (q : Parameters) (E : Event) (A : Finset Site)
    (x : Path q.N) : markedStatistic s q E A x = ∑ v ∈ A, (markedCount s q E v x : ℝ) := by
  unfold markedStatistic
  calc
    _ = ∑ i : Fin q.N, ∑ v ∈ A,
        if visits q.geometry v (particle x i) ∧ pathEvent s q E (particle x i)
          then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases he : pathEvent s q E (particle x i)
      · simp only [he, ite_true, visitsTo, Finset.card_eq_sum_ones, Nat.cast_sum,
          Finset.sum_filter, and_true, apply_ite (fun n : ℕ => (n:ℝ)), Nat.cast_one, Nat.cast_zero]
      · simp [he]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v hv
      simp only [markedCount, Finset.card_eq_sum_ones, Nat.cast_sum,
        Finset.sum_filter, apply_ite (fun n : ℕ => (n:ℝ)), Nat.cast_one, Nat.cast_zero]

theorem bad_markedCount (s : Spatial) (q : Parameters) (H : ℝ) (j : Trajectory)
    (v : Site) (x : Path q.N) (h : bad s q H (testIndex j) v x) :
    testThreshold s q H j ≤ (markedCount s q (testEvent j) v x : ℝ) := by
  cases j with
  | visitors =>
      have hh : H*density q < visitorCount q.geometry v x := by simpa [bad, testIndex] using h
      simpa [testThreshold, testEvent, markedCount, pathEvent, visitorCount] using hh.le
  | diameter =>
      have hh : s.theta*density q ≤ longCount q.geometry v x := by simpa [bad, testIndex] using h
      have heq : markedCount s q .diameter v x = longCount q.geometry v x := by rfl
      change s.theta*density q ≤ (markedCount s q .diameter v x : ℝ)
      rw [heq]
      exact hh
  | irregular =>
      have hh : ¬(∀ i, visits q.geometry v (particle x i) → regular s q (particle x i)) := by
        simpa [bad, testIndex] using h
      push Not at hh
      obtain ⟨i, hvis, hirr⟩ := hh
      have hn : 0 < markedCount s q .irregular v x := by
        apply Finset.card_pos.mpr
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvis, hirr⟩⟩
      change (1:ℝ) ≤ (markedCount s q .irregular v x : ℝ)
      exact_mod_cast hn

theorem statisticDoubleCount (s : Spatial) : StatisticDoubleCountStatement s := by
  intro q A H j x hx
  rw [markedStatistic_eq]
  calc
    _ = ∑ _v ∈ A, testThreshold s q H j := by simp [nsmul_eq_mul, mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun v hv => bad_markedCount s q H j v x (hx v hv)

theorem markedStatistic_nonneg (s : Spatial) (q : Parameters) (E : Event)
    (A : Finset Site) (x : Path q.N) : 0 ≤ markedStatistic s q E A x := by
  unfold markedStatistic
  apply Finset.sum_nonneg
  intro i hi
  split_ifs <;> positivity

theorem momentLower (s : Spatial) : MomentLowerStatement s := by
  intro q E A lam hprob hlam
  let : IsProbabilityMeasure (purifiedPaths q) := hprob
  unfold markedMoment
  calc
    (1 : ℝ≥0∞) = ∫⁻ _x, (1 : ℝ≥0∞) ∂purifiedPaths q := by simp
    _ ≤ _ := lintegral_mono fun x => ENNReal.one_le_ofReal.mpr
      (Real.one_le_exp_iff.mpr (mul_nonneg hlam.le (markedStatistic_nonneg s q E A x)))

end SFLean.Full.Thermal.Slab
