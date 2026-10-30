module

public import SFLean.W.ARW012.GaussianMoments

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace SFLean.Full.W.ARW012
open SFLean.Full.Defs.Paths SFLean.Full.Area

lemma product_memLp_two {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [SFinite ν] {f : A → ℝ} {g : B → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    MemLp (fun p : A × B => f p.1 * g p.2) 2 (μ.prod ν) := by
  apply (memLp_two_iff_integrable_sq
    (hf.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable.comp_snd)).2
  simpa only [Pi.mul_apply, mul_pow] using hf.integrable_sq.mul_prod hg.integrable_sq

lemma product_pair_integral {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν] (f g : A → ℝ) (u v : B → ℝ)
    (hf : Integrable (fun x => f x * g x) μ)
    (hu : Integrable (fun y => u y * v y) ν) :
    (∫ p : A × B, (f p.1 * u p.2) * (g p.1 * v p.2) ∂μ.prod ν) =
      (∫ x, f x * g x ∂μ) * ∫ y, u y * v y ∂ν := by
  calc
    _ = ∫ p : A × B, (f p.1 * g p.1) * (u p.2 * v p.2) ∂μ.prod ν := by
      apply integral_congr_ae
      filter_upwards [] with p
      ring
    _ = _ := by
      rw [integral_prod (f := fun p : A × B => (f p.1 * g p.1) * (u p.2 * v p.2))
        (hf.mul_prod hu)]
      simp only [integral_const_mul, integral_mul_const]

lemma integral_sub_mul_sub {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {f g u v : A → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (∫ x, (f x - g x) * (u x - v x) ∂μ) =
      ((∫ x, f x * u x ∂μ) - ∫ x, f x * v x ∂μ) -
      ((∫ x, g x * u x ∂μ) - ∫ x, g x * v x ∂μ) := by
  simp_rw [sub_mul, mul_sub]
  rw [integral_sub (f := fun x => f x * u x - f x * v x)
    (g := fun x => g x * u x - g x * v x)
    ((hf.integrable_mul hu).sub (hf.integrable_mul hv))
    ((hg.integrable_mul hu).sub (hg.integrable_mul hv)),
    integral_sub (f := fun x => f x * u x) (g := fun x => f x * v x)
      (hf.integrable_mul hu) (hf.integrable_mul hv),
    integral_sub (f := fun x => g x * u x) (g := fun x => g x * v x)
      (hg.integrable_mul hu) (hg.integrable_mul hv)]

section Cross
variable {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
    (t : Duration) (m : ℕ) (c : A → Fin (2^m) → R3)

def crossTerm (k : Fin (2^m)) (p : A × (Fin (2^m) → R3)) : R3 :=
  cross3 (p.2 k) (c p.1 k)

def tensorTerm (k : Fin (2^m)) (i j : Fin 3) (p : A × (Fin (2^m) → R3)) : ℝ :=
  p.2 k i * c p.1 k j

omit [MeasurableSpace A] in
lemma crossTerm_coord0 (k : Fin (2^m)) (p : A × (Fin (2^m) → R3)) :
    crossTerm m c k p 0 = tensorTerm m c k 1 2 p - tensorTerm m c k 2 1 p := rfl

omit [MeasurableSpace A] in
lemma crossTerm_coord1 (k : Fin (2^m)) (p : A × (Fin (2^m) → R3)) :
    crossTerm m c k p 1 = tensorTerm m c k 2 0 p - tensorTerm m c k 0 2 p := rfl

omit [MeasurableSpace A] in
lemma crossTerm_coord2 (k : Fin (2^m)) (p : A × (Fin (2^m) → R3)) :
    crossTerm m c k p 2 = tensorTerm m c k 0 1 p - tensorTerm m c k 1 0 p := rfl

lemma midpoint_probability : IsProbabilityMeasure (midpointNoiseLaw t m) := by
  unfold midpointNoiseLaw
  infer_instance

variable (hc : ∀ k i, MemLp (fun x => c x k i) 2 μ)

omit [IsProbabilityMeasure μ] in
include hc in
lemma tensorTerm_memLp (k : Fin (2^m)) (i j : Fin 3) :
    MemLp (tensorTerm m c k i j) 2 (μ.prod (midpointNoiseLaw t m)) := by
  let := midpoint_probability t m
  exact MemLp.ae_eq (Filter.Eventually.of_forall fun p => mul_comm _ _)
    (product_memLp_two (hc k j) (midpoint_memLp t m k i))

include hc in
lemma tensorTerm_mean (k : Fin (2^m)) (i j : Fin 3) :
    (∫ p, tensorTerm m c k i j p ∂μ.prod (midpointNoiseLaw t m)) = 0 := by
  let := midpoint_probability t m
  calc
    _ = ∫ p : A × (Fin (2^m) → R3), c p.1 k j * p.2 k i ∂μ.prod (midpointNoiseLaw t m) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun p => mul_comm _ _
    _ = _ := by
      have hi := ((hc k j).integrable (by norm_num)).mul_prod
        ((midpoint_memLp t m k i).integrable (by norm_num))
      rw [integral_prod (f := fun p : A × (Fin (2^m) → R3) => c p.1 k j * p.2 k i) hi]
      simp only [integral_const_mul, midpoint_mean, mul_zero, integral_zero]

include hc in
lemma tensorTerm_pair (k l : Fin (2^m)) (i j a b : Fin 3) :
    (∫ p, tensorTerm m c k i j p * tensorTerm m c l a b p
      ∂μ.prod (midpointNoiseLaw t m)) =
      if k = l then (t.val / (2 * (2 : ℝ)^m)) * delta i a *
        (∫ x, c x k j * c x l b ∂μ) else 0 := by
  let := midpoint_probability t m
  calc
    _ = ∫ p : A × (Fin (2^m) → R3), (c p.1 k j * p.2 k i) *
        (c p.1 l b * p.2 l a) ∂μ.prod (midpointNoiseLaw t m) := by
      apply integral_congr_ae
      filter_upwards [] with p
      unfold tensorTerm
      ring
    _ = _ := by
      rw [product_pair_integral (fun x => c x k j) (fun x => c x l b)
        (fun z : Fin (2^m) → R3 => z k i) (fun z : Fin (2^m) → R3 => z l a)
        ((hc k j).integrable_mul (hc l b))
        ((midpoint_memLp t m k i).integrable_mul (midpoint_memLp t m l a)),
        midpoint_second]
      split_ifs <;> ring

omit [IsProbabilityMeasure μ] in
include hc in
lemma crossTerm_memLp (k : Fin (2^m)) (i : Fin 3) :
    MemLp (fun p => crossTerm m c k p i) 2 (μ.prod (midpointNoiseLaw t m)) := by
  have h := tensorTerm_memLp t m c hc k
  fin_cases i
  · exact (h 1 2).sub (h 2 1)
  · exact (h 2 0).sub (h 0 2)
  · exact (h 0 1).sub (h 1 0)

include hc in
lemma crossTerm_mean (k : Fin (2^m)) (i : Fin 3) :
    (∫ p, crossTerm m c k p i ∂μ.prod (midpointNoiseLaw t m)) = 0 := by
  let := midpoint_probability t m
  have h := tensorTerm_memLp t m c hc k
  have hm := tensorTerm_mean (μ := μ) t m c hc k
  fin_cases i <;>
    simp only [Fin.reduceFinMk, crossTerm_coord0, crossTerm_coord1, crossTerm_coord2]
  · change (∫ p, tensorTerm m c k 1 2 p - tensorTerm m c k 2 1 p ∂_) = 0
    rw [integral_sub ((h 1 2).integrable (by norm_num)) ((h 2 1).integrable (by norm_num)), hm, hm, sub_self]
  · change (∫ p, tensorTerm m c k 2 0 p - tensorTerm m c k 0 2 p ∂_) = 0
    rw [integral_sub ((h 2 0).integrable (by norm_num)) ((h 0 2).integrable (by norm_num)), hm, hm, sub_self]
  · change (∫ p, tensorTerm m c k 0 1 p - tensorTerm m c k 1 0 p ∂_) = 0
    rw [integral_sub ((h 0 1).integrable (by norm_num)) ((h 1 0).integrable (by norm_num)), hm, hm, sub_self]

include hc in
lemma crossTerm_pair (k l : Fin (2^m)) (i j : Fin 3) :
    (∫ p, crossTerm m c k p i * crossTerm m c l p j
      ∂μ.prod (midpointNoiseLaw t m)) =
      if k = l then (t.val / (2 * (2 : ℝ)^m)) *
        (((∑ a : Fin 3, ∫ x, c x k a * c x k a ∂μ) * delta i j) -
          ∫ x, c x k j * c x k i ∂μ) else 0 := by
  have h := tensorTerm_memLp t m c hc
  have hp := tensorTerm_pair (μ := μ) t m c hc
  by_cases hkl : k = l
  · subst l
    rw [ite_eq_left rfl]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.reduceFinMk, crossTerm_coord0, crossTerm_coord1, crossTerm_coord2] <;>
      rw [integral_sub_mul_sub (h k _ _) (h k _ _) (h k _ _) (h k _ _)] <;>
      simp [hp, delta, Fin.sum_univ_three, mul_comm] <;> ring
  · rw [ite_eq_right hkl]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.reduceFinMk, crossTerm_coord0, crossTerm_coord1, crossTerm_coord2] <;>
      rw [integral_sub_mul_sub (h k _ _) (h k _ _) (h l _ _) (h l _ _)] <;>
      simp [hp, hkl]

end Cross
end SFLean.Full.W.ARW012
