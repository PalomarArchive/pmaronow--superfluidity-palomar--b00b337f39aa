module

public import SFLean.Full.Area.MomentNodes
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace SFLean.Full.W.ARW012
open SFLean.Full.Defs.Paths SFLean.Full.Area

lemma preserving_integral {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {f : A → B} (h : MeasurePreserving f μ ν)
    (g : B → ℝ) (hg : Integrable g ν) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  have hm : AEStronglyMeasurable g (μ.map f) := by
    rw [h.map_eq]
    exact hg.aestronglyMeasurable
  have hi := integral_map (μ := μ) h.measurable.aemeasurable hm
  rw [h.map_eq] at hi
  exact hi.symm

lemma pi_pair_integral {ι A : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace A]
    (ν : Measure A) [IsProbabilityMeasure ν] (k l : ι) (f g : A → ℝ)
    (hf : Measurable f) (hg : Measurable g)
    (hf2 : MemLp f 2 ν) (hg2 : MemLp g 2 ν) :
    (∫ x, f (x k) * g (x l) ∂Measure.pi (fun _ : ι => ν)) =
      if k = l then ∫ x, f x * g x ∂ν else (∫ x, f x ∂ν) * ∫ x, g x ∂ν := by
  classical
  by_cases h : k = l
  · subst l
    simp only
    exact preserving_integral (measurePreserving_eval (fun _ : ι => ν) k)
      (fun x => f x * g x) (hf2.integrable_mul hg2)
  · rw [ite_eq_right h]
    have hi := (ProbabilityTheory.iIndepFun_pi (μ := fun _ : ι => ν)
      (X := fun _ => id) (fun _ => aemeasurable_id)).indepFun h
    calc
      _ = (∫ x, f (x k) ∂Measure.pi (fun _ : ι => ν)) *
          (∫ x, g (x l) ∂Measure.pi (fun _ : ι => ν)) := by
        simpa only [Function.comp_apply, id_eq] using
          (hi.comp hf hg).integral_fun_mul_eq_mul_integral
            ((hf.comp (measurable_pi_apply k)).aestronglyMeasurable)
            ((hg.comp (measurable_pi_apply l)).aestronglyMeasurable)
      _ = _ := congrArg₂ (· * ·)
        (preserving_integral (measurePreserving_eval (fun _ : ι => ν) k) f (hf2.integrable (by norm_num)))
        (preserving_integral (measurePreserving_eval (fun _ : ι => ν) l) g (hg2.integrable (by norm_num)))

def vectorGaussian (v : ℝ≥0) : Measure R3 :=
  (Measure.pi (fun _ : Fin 3 => ProbabilityTheory.gaussianReal 0 v)).map (WithLp.toLp 2)

lemma vectorGaussian_probability (v : ℝ≥0) : IsProbabilityMeasure (vectorGaussian v) := by
  unfold vectorGaussian
  infer_instance

lemma vectorGaussian_memLp (v : ℝ≥0) (i : Fin 3) :
    MemLp (fun x : R3 => x i) 2 (vectorGaussian v) := by
  rw [vectorGaussian, memLp_map_measure_iff (by fun_prop) (by fun_prop)]
  exact (ProbabilityTheory.memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin 3 => ProbabilityTheory.gaussianReal 0 v) i)

lemma vectorGaussian_mean (v : ℝ≥0) (i : Fin 3) :
    (∫ x : R3, x i ∂vectorGaussian v) = 0 := by
  rw [vectorGaussian, integral_map (by fun_prop) (by fun_prop)]
  change (∫ x, x i ∂Measure.pi (fun _ : Fin 3 => ProbabilityTheory.gaussianReal 0 v)) = 0
  calc
    _ = ∫ x : ℝ, x ∂ProbabilityTheory.gaussianReal 0 v :=
      preserving_integral (measurePreserving_eval
        (fun _ : Fin 3 => ProbabilityTheory.gaussianReal 0 v) i) id
        ((ProbabilityTheory.memLp_id_gaussianReal' 2 (by norm_num)).integrable (by norm_num))
    _ = 0 := ProbabilityTheory.integral_id_gaussianReal

lemma vectorGaussian_second (v : ℝ≥0) (i j : Fin 3) :
    (∫ x : R3, x i * x j ∂vectorGaussian v) = (v : ℝ) * delta i j := by
  rw [vectorGaussian, integral_map (by fun_prop) (by fun_prop)]
  change (∫ x, x i * x j ∂Measure.pi (fun _ : Fin 3 => ProbabilityTheory.gaussianReal 0 v)) = _
  have hh := pi_pair_integral (ProbabilityTheory.gaussianReal 0 v) i j id id
    measurable_id measurable_id
    (ProbabilityTheory.memLp_id_gaussianReal' 2 (by norm_num))
    (ProbabilityTheory.memLp_id_gaussianReal' 2 (by norm_num))
  dsimp only [id_eq] at hh
  rw [hh]
  have hs : (∫ x : ℝ, x * x ∂ProbabilityTheory.gaussianReal 0 v) = (v : ℝ) := by
    have hv := ProbabilityTheory.variance_fun_id_gaussianReal (μ := 0) (v := v)
    rw [ProbabilityTheory.variance_eq_integral (X := fun x : ℝ => x)
      measurable_id.aemeasurable] at hv
    simpa only [ProbabilityTheory.integral_id_gaussianReal, sub_zero, pow_two] using hv
  simp [hs, ProbabilityTheory.integral_id_gaussianReal, delta]

lemma midpoint_memLp (t : Duration) (m : ℕ) (k : Fin (2^m)) (i : Fin 3) :
    MemLp (fun z => z k i) 2 (midpointNoiseLaw t m) := by
  let v := Real.toNNReal (t.val / (2 * (2 : ℝ)^m))
  let := vectorGaussian_probability v
  exact (vectorGaussian_memLp v i).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin (2^m) => vectorGaussian v) k)

lemma midpoint_mean (t : Duration) (m : ℕ) (k : Fin (2^m)) (i : Fin 3) :
    (∫ z, z k i ∂midpointNoiseLaw t m) = 0 := by
  let v := Real.toNNReal (t.val / (2 * (2 : ℝ)^m))
  let := vectorGaussian_probability v
  change (∫ z, z k i ∂Measure.pi (fun _ : Fin (2^m) => vectorGaussian v)) = 0
  rw [preserving_integral (measurePreserving_eval
    (fun _ : Fin (2^m) => vectorGaussian v) k) (fun z : R3 => z i)
      ((vectorGaussian_memLp v i).integrable (by norm_num))]
  exact vectorGaussian_mean v i

lemma midpoint_second (t : Duration) (m : ℕ) (k l : Fin (2^m)) (i j : Fin 3) :
    (∫ z, z k i * z l j ∂midpointNoiseLaw t m) =
      if k = l then (t.val / (2 * (2 : ℝ)^m)) * delta i j else 0 := by
  let v := Real.toNNReal (t.val / (2 * (2 : ℝ)^m))
  let := vectorGaussian_probability v
  change (∫ z, z k i * z l j ∂Measure.pi (fun _ : Fin (2^m) => vectorGaussian v)) = _
  rw [pi_pair_integral (vectorGaussian v) k l (fun z : R3 => z i)
    (fun z : R3 => z j) (by fun_prop) (by fun_prop)
    (vectorGaussian_memLp v i) (vectorGaussian_memLp v j)]
  rw [vectorGaussian_second, vectorGaussian_mean, vectorGaussian_mean]
  simp only [zero_mul]
  congr 1
  rw [Real.coe_toNNReal _ (div_nonneg t.property.le (by positivity))]

end SFLean.Full.W.ARW012
