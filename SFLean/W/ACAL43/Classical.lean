module

public import SFLean.Full.Entropy.Mixture
public import SFLean.W.ENW006.GibbsRelative

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal

namespace SFLean.Full.W.ACAL43
open SFLean.Full.Entropy

def finiteMoment {k : ℕ} (q a : Fin k → ℝ) : ℝ :=
  ∑ i, q i * Real.exp (2 * a i)

def finiteTilt {k : ℕ} (q a : Fin k → ℝ) (i : Fin k) : ℝ :=
  q i * Real.exp (2 * a i) / finiteMoment q a

def finiteCost {k : ℕ} (q a : Fin k → ℝ) : ℝ :=
  2 * (∑ i, finiteTilt q a i * a i) - Real.log (finiteMoment q a)

theorem finiteMoment_pos {k : ℕ} {q a : Fin k → ℝ}
    (hq : ProbabilityWeights q) : 0 < finiteMoment q a := by
  have hex : ∃ i, 0 < q i := by
    by_contra hn
    have hz : ∀ i, q i = 0 := by
      intro i
      exact le_antisymm (le_of_not_gt (fun hi => hn ⟨i, hi⟩)) (hq.1 i)
    have h := hq.2
    simp only [hz, Finset.sum_const_zero] at h
    norm_num at h
  obtain ⟨i, hi⟩ := hex
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hq.1 j) (Real.exp_pos _).le)
    ⟨i, Finset.mem_univ i, mul_pos hi (Real.exp_pos _)⟩

theorem finiteTilt_compatible {k : ℕ} {q a : Fin k → ℝ}
    (hq : ProbabilityWeights q) : CompatibleWeights (finiteTilt q a) q := by
  have hM := finiteMoment_pos (a := a) hq
  refine ⟨⟨fun i => div_nonneg (mul_nonneg (hq.1 i) (Real.exp_pos _).le) hM.le,
    ?_⟩, hq, ?_⟩
  · simp only [finiteTilt, ← Finset.sum_div]
    exact div_self hM.ne'
  · intro i hi
    by_contra hn
    have hz : q i = 0 := le_antisymm (le_of_not_gt hn) (hq.1 i)
    simp [finiteTilt, hz] at hi

theorem finiteTilt_log {k : ℕ} {q a : Fin k → ℝ}
    (hq : ProbabilityWeights q) {i : Fin k} (hi : 0 < q i) :
    Real.log (finiteTilt q a i) =
      Real.log (q i) + 2 * a i - Real.log (finiteMoment q a) := by
  rw [finiteTilt, Real.log_div (mul_ne_zero hi.ne' (Real.exp_ne_zero _))
    (finiteMoment_pos (a := a) hq).ne',
    Real.log_mul hi.ne' (Real.exp_ne_zero _), Real.log_exp]

theorem finiteTilt_scalar_cost {k : ℕ} {q a : Fin k → ℝ}
    (hq : ProbabilityWeights q) (i : Fin k) :
    0 ≤ finiteTilt q a i * (2 * a i - Real.log (finiteMoment q a)) +
      q i - finiteTilt q a i ∧
    scalarRelative (finiteTilt q a i) (q i) = ENNReal.ofReal
      (finiteTilt q a i * (2 * a i - Real.log (finiteMoment q a)) +
        q i - finiteTilt q a i) := by
  by_cases hi : q i = 0
  · simp [hi, finiteTilt, scalarRelative]
  · have hqi : 0 < q i := lt_of_le_of_ne (hq.1 i) (Ne.symm hi)
    have hp := (finiteTilt_compatible (a := a) hq).1.1 i
    have heq : q i - finiteTilt q a i + finiteTilt q a i * (-Real.log (q i)) -
        Real.negMulLog (finiteTilt q a i) =
        finiteTilt q a i * (2 * a i - Real.log (finiteMoment q a)) +
          q i - finiteTilt q a i := by
      rw [Real.negMulLog, finiteTilt_log hq hqi]
      ring
    constructor
    · rw [← heq]
      exact SFLean.Full.W.ENW006.scalar_relative_cost_nonneg hp hqi
    · rw [SFLean.Full.W.ENW006.scalarRelative_eq_of_pos hp hqi, heq]

theorem finiteTilt_sum_cost {k : ℕ} {q a : Fin k → ℝ}
    (hq : ProbabilityWeights q) :
    (∑ i, (finiteTilt q a i * (2 * a i - Real.log (finiteMoment q a)) +
      q i - finiteTilt q a i)) = finiteCost q a := by
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, hq.2, (finiteTilt_compatible (a := a) hq).1.2]
  simp only [finiteCost]
  rw [show (∑ i, finiteTilt q a i * (2 * a i)) =
    2 * ∑ i, finiteTilt q a i * a i by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring]
  ring

theorem finiteCost_nonneg {k : ℕ} {q a : Fin k → ℝ}
    (hq : ProbabilityWeights q) : 0 ≤ finiteCost q a := by
  rw [← finiteTilt_sum_cost hq]
  exact Finset.sum_nonneg (fun i _ => (finiteTilt_scalar_cost hq i).1)

theorem finiteTilt_classicalRelative {k : ℕ} {q a : Fin k → ℝ}
    (hq : ProbabilityWeights q) :
    classicalRelative (finiteTilt q a) q = ENNReal.ofReal (finiteCost q a) := by
  simp only [classicalRelative, (finiteTilt_scalar_cost hq _).2]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (finiteTilt_scalar_cost hq i).1),
    finiteTilt_sum_cost hq]

end SFLean.Full.W.ACAL43
