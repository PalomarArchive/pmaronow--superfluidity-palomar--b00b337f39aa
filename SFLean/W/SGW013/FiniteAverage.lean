module

public import SFLean.Full.Surgery.GlobalNodes

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace SFLean.Full.W.SGW013

lemma average_complement {ι : Type*} (s : Finset ι) (c : ℝ≥0∞)
    (hn : c * (s.card : ℝ≥0∞) = 1)
    (f : ι → ℝ≥0∞) (hf : ∀ a ∈ s, f a ≤ 1) :
    c * ∑ a ∈ s, (1 - f a) = 1 - c * ∑ a ∈ s, f a := by
  apply ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top
  calc
    _ = c * ∑ a ∈ s, ((1 - f a) + f a) := by
      rw [← mul_add, Finset.sum_add_distrib]
    _ = c * ∑ _a ∈ s, 1 := by
      congr 1
      exact Finset.sum_congr rfl (fun a ha => tsub_add_cancel_of_le (hf a ha))
    _ = 1 := by simpa using hn

lemma completion_average_apply {X : Type} {ι : Type*} [MeasurableSpace X]
    (s : Finset ι) (c : ℝ≥0∞)
    (hn : c * (s.card : ℝ≥0∞) = 1)
    (q : ι → Kernel X X) (qavg : Kernel X X)
    (hq : ∀ a ∈ s, ∀ x, q a x Set.univ ≤ 1)
    (hav : ∀ x A, qavg x A = c * ∑ a ∈ s, q a x A)
    (x : X) (A : Set X) :
    SFLean.Variance.completion qavg x A =
      c * ∑ a ∈ s, SFLean.Variance.completion (q a) x A := by
  simp only [SFLean.Variance.completion_apply, Measure.add_apply,
    Measure.smul_apply, smul_eq_mul]
  rw [hav x A, hav x Set.univ,
    ← average_complement s c hn (fun a => q a x Set.univ) (fun a ha => hq a ha x)]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, mul_add, mul_assoc]

lemma density_average {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) (s : Finset ι) (c : ℝ≥0∞)
    (Q : Kernel X X) (Qa : ι → Kernel X X) (L : ι → X → ℝ≥0∞)
    (hL : ∀ a ∈ s, Measurable (L a))
    (hd : ∀ a ∈ s, μ.bind (Qa a) = μ.withDensity (L a))
    (hQ : ∀ x A, Q x A = c * ∑ a ∈ s, Qa a x A) :
    μ.bind Q = μ.withDensity (fun x => c * ∑ a ∈ s, L a x) := by
  ext A hA
  rw [Measure.bind_apply hA Q.aemeasurable, withDensity_apply _ hA]
  simp_rw [hQ]
  rw [lintegral_const_mul c (Finset.measurable_sum s (fun a _ => (Qa a).measurable_coe hA)),
    lintegral_finsetSum s (fun a _ => (Qa a).measurable_coe hA),
    lintegral_const_mul c (Finset.measurable_sum s hL), lintegral_finsetSum s hL]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Measure.bind_apply hA (Qa a).aemeasurable, hd a ha, withDensity_apply _ hA]

lemma centered_average_square {ι : Type*} (s : Finset ι) (c : ℝ)
    (hn : c * (s.card : ℝ) = 1) (f : ι → ℝ) :
    (c * ∑ a ∈ s, f a - 1) ^ 2 =
      c ^ 2 * ∑ a ∈ s, ∑ b ∈ s, (f a - 1) * (f b - 1) := by
  have heq : c * ∑ a ∈ s, f a - 1 = c * ∑ a ∈ s, (f a - 1) := by
    rw [Finset.sum_sub_distrib, mul_sub]
    simp [hn]
  rw [heq, mul_pow, pow_two (∑ a ∈ s, (f a - 1)), Finset.sum_mul]
  simp_rw [Finset.mul_sum]

end SFLean.Full.W.SGW013
