module

public import SFLean.Full.Area.SeriesNodes
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace SFLean.Full.W.ARW050
open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem noise_probability : IsProbabilityMeasure noiseLaw := by
  unfold noiseLaw
  infer_instance

theorem noise3_probability : IsProbabilityMeasure noise3Law := by
  let := noise_probability
  unfold noise3Law
  infer_instance

theorem coefficient_preserving (j : Index) (i : Fin 3) :
    MeasurePreserving (fun ξ : Noise3 => coefficient ξ j i) noise3Law
      (gaussianReal 0 1) := by
  let := noise_probability
  exact (measurePreserving_eval_infinitePi (fun _ : Index => gaussianReal 0 1) j).comp
    (measurePreserving_eval (fun _ : Fin 3 => noiseLaw) i)

theorem coefficient_memLp (j : Index) (i : Fin 3) :
    MemLp (fun ξ : Noise3 => coefficient ξ j i) 2 noise3Law :=
  (coefficient_preserving j i).hasLaw.memLp (memLp_id_gaussianReal 2)

theorem coefficient_mean (j : Index) (i : Fin 3) :
    (∫ ξ, coefficient ξ j i ∂noise3Law) = 0 := by
  rw [(coefficient_preserving j i).hasLaw.integral_eq, integral_id_gaussianReal]

theorem coordinate_mean (j : Index) (i : Fin 3) :
    (∫ ξ : Noise3, ξ i j ∂noise3Law) = 0 := coefficient_mean j i

theorem coefficient_square (j : Index) (i : Fin 3) :
    (∫ ξ, coefficient ξ j i ^ 2 ∂noise3Law) = 1 := by
  have h := (coefficient_preserving j i).hasLaw.variance_eq
  rw [variance_eq_integral (coefficient_preserving j i).measurable.aemeasurable,
    coefficient_mean] at h
  simpa using h

theorem independent_coefficients :
    iIndepFun (fun p : Fin 3 × Index => fun ξ : Noise3 => ξ p.1 p.2) noise3Law := by
  unfold noise3Law noiseLaw
  rw [← Measure.infinitePi_eq_pi]
  exact iIndepFun_uncurry_infinitePi' (fun (_ : Fin 3) (_ : Index) => gaussianReal 0 1)
    (X := fun _ _ x => x) (by fun_prop)

theorem detail_second (m : ℕ) (k l : Fin (2^m)) (i j : Fin 3) :
    (∫ ξ, detailCoordinates m ξ k i * detailCoordinates m ξ l j ∂noise3Law) =
      if k = l then delta i j else 0 := by
  classical
  by_cases hkl : k = l
  · subst l
    by_cases hij : i = j
    · subst j
      simpa [detailCoordinates, delta, pow_two] using
        coefficient_square (.inr ⟨m,k⟩) i
    · have hp : (i, (.inr ⟨m,k⟩ : Index)) ≠ (j, .inr ⟨m,k⟩) := by
        simpa using hij
      have h := (independent_coefficients.indepFun hp).integral_fun_mul_eq_mul_integral
        (coefficient_memLp (.inr ⟨m,k⟩) i).aestronglyMeasurable
        (coefficient_memLp (.inr ⟨m,k⟩) j).aestronglyMeasurable
      simpa [detailCoordinates, coefficient, coordinate_mean, delta, hij] using h
  · have hp : (i, (.inr ⟨m,k⟩ : Index)) ≠ (j, .inr ⟨m,l⟩) := by
      simp_all
    have h := (independent_coefficients.indepFun hp).integral_fun_mul_eq_mul_integral
      (coefficient_memLp (.inr ⟨m,k⟩) i).aestronglyMeasurable
      (coefficient_memLp (.inr ⟨m,l⟩) j).aestronglyMeasurable
    simpa [detailCoordinates, coefficient, coordinate_mean, hkl] using h

theorem independent_memLp_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (h : IndepFun f g μ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    MemLp (fun x => f x * g x) 2 μ := by
  apply (memLp_two_iff_integrable_sq
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)).2
  have hi := (h.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)).integrable_mul
    hf.integrable_sq hg.integrable_sq
  change Integrable (fun x => f x ^ 2 * g x ^ 2) μ at hi
  simpa only [Pi.mul_apply, mul_pow] using hi

theorem measurable_head (m : ℕ) : Measurable (headCoordinates m) := by
  unfold headCoordinates
  fun_prop

theorem measurable_detail (m : ℕ) : Measurable (detailCoordinates m) := by
  unfold detailCoordinates coefficient
  fun_prop

theorem head_detail_independent (blocks : CoefficientBlocksStatement) (m : ℕ) :
    IndepFun (headCoordinates m) (detailCoordinates m) noise3Law := by
  let := noise3_probability
  let : IsProbabilityMeasure (detailLaw m) := by
    unfold detailLaw standardVectorLaw
    infer_instance
  have hmap : noise3Law.map (detailCoordinates m) = detailLaw m := by
    have h := congrArg (Measure.map Prod.snd) (blocks m)
    simpa only [Measure.map_map measurable_snd
      ((measurable_head m).prodMk (measurable_detail m)), Function.comp_def,
      Measure.map_snd_prod, measure_univ, one_smul] using h
  apply (indepFun_iff_map_prod_eq_prod_map_map
    (measurable_head m).aemeasurable (measurable_detail m).aemeasurable).2
  rw [hmap]
  exact blocks m

theorem detail_chord_independent (blocks : CoefficientBlocksStatement)
    (coarse : CoarseChordStatement) (grid : SeriesGridStatement)
    (series : GaussianSeriesStatement) (m : ℕ) :
    IndepFun (detailCoordinates m) (fun ξ => chord m (seriesPath ξ)) noise3Law := by
  obtain ⟨F, hF, heq⟩ := coarse grid series m
  exact ((head_detail_independent blocks m).symm.comp measurable_id hF).congr
    Filter.EventuallyEq.rfl (heq.mono fun _ h => h.symm)

end SFLean.Full.W.ARW050
