module

public import SFLean.W.HFKA01.ConvolutionError
public import SFLean.W.HFKA01.ConvolutionIncrement
public import SFLean.W.HFKA01.Mollifier

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter ProbabilityTheory
open SFLean.Full.Defs SFLean.Full.Operators
open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.HFKA01



theorem kernelConvolution_L2_tendsto {ι : Type} [Fintype ι] [DecidableEq ι] (φ : ℕ → Euclidean ι → ℝ)
    (hs : ∀ n, ContDiff ℝ ∞ (φ n)) (hc : ∀ n, HasCompactSupport (φ n))
    (hn : ∀ n X, 0 ≤ φ n X) (h1 : ∀ n, (∫ X, φ n X ∂euclideanLaw ι) = 1)
    (hlocal : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, tsupport (φ n) ⊆ Metric.ball 0 ε)
    (g : EuclideanL2 ι) :
    Tendsto (fun n => (kernelConvolution_memLp (hs n) (hc n) (hn n) (h1 n) g).toLp
      (kernelConvolution ι (φ n) g)) atTop (𝓝 g) := by
  let : Measure.IsAddHaarMeasure (euclideanLaw ι) := by unfold euclideanLaw; infer_instance
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : Tendsto (fun Y => ‖translation ι Y g - g‖) (𝓝 0) (𝓝 0) := by
    simpa only [translation_zero, sub_self, norm_zero] using
      (((translation_continuous ι g).tendsto 0).sub_const g).norm
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (ht.eventually (gt_mem_nhds (half_pos hε)))
  filter_upwards [hlocal δ hδ] with n hnlocal
  have hb : (∫⁻ Y, ENNReal.ofReal (φ n Y) * ENNReal.ofReal (‖translation ι Y g - g‖ ^ 2)
      ∂euclideanLaw ι) ≤ ENNReal.ofReal ((ε / 2) ^ 2) := by
    calc
      _ ≤ ∫⁻ Y, ENNReal.ofReal (φ n Y) * ENNReal.ofReal ((ε / 2) ^ 2) ∂euclideanLaw ι := by
        apply lintegral_mono
        intro Y
        by_cases hY : φ n Y = 0
        · simp only [hY, ENNReal.ofReal_zero, zero_mul, le_refl]
        · have hsq : ‖translation ι Y g - g‖ ^ 2 ≤ (ε / 2) ^ 2 :=
            (sq_le_sq₀ (norm_nonneg _) (half_pos hε).le).mpr
              (hball (hnlocal (subset_tsupport _ hY))).le
          exact mul_le_mul le_rfl (ENNReal.ofReal_le_ofReal hsq) (by positivity) (by positivity)
      _ = _ := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          ← ofReal_integral_eq_lintegral_ofReal
            ((hs n).continuous.integrable_of_hasCompactSupport (hc n))
            (Eventually.of_forall (hn n)), h1 n, ENNReal.ofReal_one, one_mul]
  have hsq := (kernelConvolution_L2_error_le (hs n) (hc n) (hn n) (h1 n) g).trans hb
  have hnorm : ‖(kernelConvolution_memLp (hs n) (hc n) (hn n) (h1 n) g).toLp
      (kernelConvolution ι (φ n) g) - g‖ ≤ ε / 2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (half_pos hε).le).mp
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg (ε / 2))).mp hsq
  rw [dist_eq_norm]
  exact hnorm.trans_lt (half_lt_self hε)

theorem smoothGaussianApproximation (ι : Type) [Fintype ι] [DecidableEq ι]
    (g : EuclideanL2 ι) :
    ∃ (f : ℕ → Euclidean ι → ℂ) (hm : ∀ k, MemLp (f k) 2 (euclideanLaw ι)),
      (∀ k, ContDiff ℝ ∞ (f k)) ∧
      (∀ k, ‖(hm k).toLp (f k)‖ ≤ ‖g‖) ∧
      Tendsto (fun k => (hm k).toLp (f k)) atTop (𝓝 g) ∧
      ∀ k (t : ℝ), 0 < t →
        gaussianIncrementEnergy ι t (f k) ≤ freeIncrementEnergy ι t g := by
  obtain ⟨φ, hφ, hlocal⟩ := exists_localized_kernels ι
  let f (n : ℕ) := kernelConvolution ι (φ n) g
  let hm (n : ℕ) := kernelConvolution_memLp (hφ n).1 (hφ n).2.1
    (hφ n).2.2.1 (hφ n).2.2.2 g
  refine ⟨f, hm, ?_, ?_, ?_, ?_⟩
  · intro n
    exact kernelConvolution_smooth (hφ n).1 (hφ n).2.1 (Lp.memLp g)
  · intro n
    exact kernelConvolution_L2_norm_le (hφ n).1 (hφ n).2.1
      (hφ n).2.2.1 (hφ n).2.2.2 g
  · exact kernelConvolution_L2_tendsto φ (fun n => (hφ n).1) (fun n => (hφ n).2.1)
      (fun n => (hφ n).2.2.1) (fun n => (hφ n).2.2.2) hlocal g
  · intro n t _ht
    exact kernelConvolution_increment_energy_le (hφ n).1.continuous (hφ n).2.1
      (hφ n).2.2.1 (hφ n).2.2.2 g t

end SFLean.Full.W.HFKA01
