module

public import SFLean.W.UFK25S.Pairing

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter ProbabilityTheory
open SFLean.Full.Defs SFLean.Full.Operators SFLean.Full.Contrib.BHYP
open SFLean.Full.Contrib.HFKA
open scoped ENNReal Topology BigOperators ContDiff ComplexConjugate

namespace SFLean.Full.W.UFK25S

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem smooth_generator_pairing_limit (f : Euclidean ι → ℂ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (g : EuclideanL2 ι)
    (hg : Integrable (g : Euclidean ι → ℂ) (euclideanLaw ι)) :
    Tendsto (fun n => ∫ x, star ((bufferTime n)⁻¹ •
      (f x - freeAverage ι (bufferTime n) f x)) * g x ∂euclideanLaw ι) atTop
      (𝓝 (inner ℂ ((negativeLaplacian_memLp hf hc).toLp (negativeLaplacian ι f)) g)) := by
  obtain ⟨M, _, hb⟩ := free_generator_bound hf hc
  have hq (n : ℕ) : Measurable (fun x => (bufferTime n)⁻¹ •
      (f x - freeAverage ι (bufferTime n) f x)) :=
    (show Continuous (fun z : ℂ => (bufferTime n)⁻¹ • z) by fun_prop).measurable.comp
      (hf.continuous.measurable.sub
        (freeAverage_measurable (bufferTime n) f hf.continuous.measurable))
  have hl := tendsto_integral_of_dominated_convergence (fun x => M * ‖g x‖)
    (F := fun n x => star ((bufferTime n)⁻¹ •
      (f x - freeAverage ι (bufferTime n) f x)) * g x)
    (f := fun x => star (negativeLaplacian ι f x) * g x)
    (fun n => ((Complex.continuous_conj.measurable.comp (hq n)).mul
      (Lp.stronglyMeasurable g).measurable).aestronglyMeasurable)
    (hg.norm.const_mul M)
    (fun n => Eventually.of_forall fun x => by
      rw [norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_right
        (hb _ (HFKA01.bufferTime_pos n) x) (norm_nonneg _))
    (Eventually.of_forall fun x =>
      (free_generator_tendsto hf hc x).star.mul tendsto_const_nhds)
  have he : (∫ x, star (negativeLaplacian ι f x) * g x ∂euclideanLaw ι) =
      inner ℂ ((negativeLaplacian_memLp hf hc).toLp (negativeLaplacian ι f)) g := by
    simpa only [Lp.toLp_coeFn, starRingEnd_apply] using
      (inner_toLp_functions (euclideanLaw ι) (negativeLaplacian ι f)
        (g : Euclidean ι → ℂ) (negativeLaplacian_memLp hf hc) (Lp.memLp g)).symm
  simpa only [he] using hl

theorem free_coefficient_eq_integral (t : Paths.Duration) (f : Euclidean ι → ℂ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hfm : MemLp f 2 (euclideanLaw ι))
    (hfi : Integrable f (euclideanLaw ι)) (g : EuclideanL2 ι)
    (hg : Integrable (g : Euclidean ι → ℂ) (euclideanLaw ι)) :
    (t.val⁻¹ : ℂ) * (inner ℂ (hfm.toLp f) g -
      star (∫ z, kernelPair (euclideanLaw ι)
        (euclideanKernel ι (fun _ => 1) univ (fun _ => 0) t) (hfm.toLp f) g z
        ∂((euclideanLaw ι).prod (euclideanLaw ι)))) =
      ∫ x, star (t.val⁻¹ • (f x - freeAverage ι t.val f x)) * g x ∂euclideanLaw ι := by
  obtain ⟨C, _, hC⟩ := (hc.isCompact_range hf.continuous).isBounded.exists_pos_norm_le
  have hfb (x : Euclidean ι) : ‖f x‖ ≤ C := hC _ ⟨x, rfl⟩
  have hA : Integrable (fun x => star (f x) * g x) (euclideanLaw ι) :=
    hg.bdd_mul (Complex.continuous_conj.measurable.comp hf.continuous.measurable).aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa only [norm_star] using hfb x)
  have hB : Integrable (fun x => star (freeAverage ι t.val f x) * g x) (euclideanLaw ι) :=
    hg.bdd_mul (Complex.continuous_conj.measurable.comp
      (freeAverage_measurable t.val f hf.continuous.measurable)).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        simpa only [norm_star] using freeAverage_bound t.val f C hfb x)
  have hinner : inner ℂ (hfm.toLp f) g =
      ∫ x, star (f x) * g x ∂euclideanLaw ι := by
    simpa only [Lp.toLp_coeFn, starRingEnd_apply] using
      inner_toLp_functions (euclideanLaw ι) f (g : Euclidean ι → ℂ) hfm (Lp.memLp g)
  rw [hinner, free_pair_conj_eq_average t _ g (hfi.congr hfm.coeFn_toLp.symm) hg]
  simp_rw [freeAverage_toLp t f hf.continuous.measurable hfm]
  rw [← integral_sub hA hB, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  simp [Complex.real_smul, Complex.star_def, mul_sub, sub_mul,
    mul_comm, mul_left_comm, mul_assoc]

end SFLean.Full.W.UFK25S
