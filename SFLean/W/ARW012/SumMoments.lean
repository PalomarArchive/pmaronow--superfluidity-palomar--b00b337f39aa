module

public import SFLean.W.ARW012.ProductMoments

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace SFLean.Full.W.ARW012
open SFLean.Full.Defs.Paths SFLean.Full.Area

lemma integral_sum_mul_sum {A ι κ : Type*} [MeasurableSpace A] [Fintype ι] [Fintype κ]
    {μ : Measure A} (f : ι → A → ℝ) (g : κ → A → ℝ)
    (hf : ∀ k, MemLp (f k) 2 μ) (hg : ∀ l, MemLp (g l) 2 μ) :
    (∫ x, (∑ k, f k x) * (∑ l, g l x) ∂μ) =
      ∑ k, ∑ l, ∫ x, f k x * g l x ∂μ := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum Finset.univ (f := fun k x => ∑ l, f k x * g l x)
    (fun k _ => integrable_finsetSum _ (fun l _ => (hf k).integrable_mul (hg l)))]
  apply Finset.sum_congr rfl
  intro k _
  exact integral_finsetSum Finset.univ (f := fun l x => f k x * g l x)
    (fun l _ => (hf k).integrable_mul (hg l))

section Sum
variable {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
    (t : Duration) (m : ℕ) (c : A → Fin (2^m) → R3)

def crossSum (p : A × (Fin (2^m) → R3)) : R3 :=
  (1/2 : ℝ) • ∑ k, crossTerm m c k p

omit [MeasurableSpace A] in
lemma crossSum_apply (p : A × (Fin (2^m) → R3)) (i : Fin 3) :
    crossSum m c p i = (1/2 : ℝ) * ∑ k, crossTerm m c k p i := by
  simp only [crossSum, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]

variable (hc : ∀ k i, MemLp (fun x => c x k i) 2 μ)

omit [IsProbabilityMeasure μ] in
include hc in
lemma crossSum_memLp : MemLp (crossSum m c) 2 (μ.prod (midpointNoiseLaw t m)) := by
  apply MemLp.of_eval_piLp
  intro i
  simp only [crossSum_apply]
  exact (memLp_finsetSum _ (fun k _ => crossTerm_memLp t m c hc k i)).const_mul (1/2)

include hc in
lemma crossSum_mean : (∫ p, crossSum m c p ∂μ.prod (midpointNoiseLaw t m)) = 0 := by
  let := midpoint_probability t m
  have h := crossTerm_memLp t m c hc
  ext i
  rw [eval_integral_piLp (fun i => ((crossSum_memLp t m c hc).integrable
    (by norm_num)).eval_piLp i)]
  simp only [crossSum_apply]
  rw [integral_const_mul, integral_finsetSum _
    (fun k _ => (h k i).integrable (by norm_num))]
  simp [crossTerm_mean t m c hc]

include hc in
lemma crossSum_second (i j : Fin 3) :
    (∫ p, crossSum m c p i * crossSum m c p j ∂μ.prod (midpointNoiseLaw t m)) =
      (1/4 : ℝ) * (t.val / (2 * (2 : ℝ)^m)) *
        ∑ k, (((∑ a : Fin 3, ∫ x, c x k a * c x k a ∂μ) * delta i j) -
          ∫ x, c x k j * c x k i ∂μ) := by
  let := midpoint_probability t m
  have h := crossTerm_memLp t m c hc
  calc
    _ = (1/4 : ℝ) * ∫ p, (∑ k, crossTerm m c k p i) *
        (∑ l, crossTerm m c l p j) ∂μ.prod (midpointNoiseLaw t m) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with p
      rw [crossSum_apply, crossSum_apply]
      ring
    _ = (1/4 : ℝ) * ∑ k, ∑ l, ∫ p, crossTerm m c k p i * crossTerm m c l p j
        ∂μ.prod (midpointNoiseLaw t m) := by
      rw [integral_sum_mul_sum (fun k p => crossTerm m c k p i)
        (fun l p => crossTerm m c l p j) (fun k => h k i) (fun l => h l j)]
    _ = _ := by
      simp_rw [crossTerm_pair t m c hc]
      simp [← Finset.mul_sum, mul_assoc]

end Sum
end SFLean.Full.W.ARW012
