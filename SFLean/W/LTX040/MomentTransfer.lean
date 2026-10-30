module

public import SFLean.Full.Winding.Vocabulary
public import SFLean.Proofs.Normal.DistributionMoments
public import SFLean.Proofs.Normal.UniformIntegrability
public import Mathlib.Probability.Moments.Variance

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.LTX040

open SFLean.Full.Defs.Paths

/-- Uniform fourth moments make every directional variance continuous under weak limits. -/
theorem directional_variance_tendsto
    (μ : ℕ → Measure R3) [∀ k, IsProbabilityMeasure (μ k)]
    (ν : Measure R3) [IsProbabilityMeasure ν]
    (hc : SFLean.Full.Winding.weaklyConverges μ ν) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ k, ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 4) ∂μ k ≤ ENNReal.ofReal M) (u : R3) :
    MemLp (fun x : R3 => inner ℝ u x) 2 ν ∧
      Tendsto (fun k => ProbabilityTheory.variance (fun x : R3 => inner ℝ u x) (μ k))
        atTop (𝓝 (ProbabilityTheory.variance (fun x : R3 => inner ℝ u x) ν)) := by
  have hi : TendstoInDistribution (fun _ => id) atTop id μ ν :=
    (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun _ => measurable_id.aemeasurable) measurable_id.aemeasurable).mpr hc
  let D : R3 → SFLean.Normal.R3 :=
    fun x => (inner ℝ u x) • (EuclideanSpace.single 0 1 : SFLean.Normal.R3)
  have hD : Continuous D := by dsimp [D]; fun_prop
  have hn (x : R3) : ‖D x‖ ^ 4 ≤ ‖u‖ ^ 4 * ‖x‖ ^ 4 := by
    simpa only [D, norm_smul, PiLp.norm_single, norm_one, mul_one, mul_pow] using
      pow_le_pow_left₀ (norm_nonneg (inner ℝ u x)) (norm_inner_le_norm u x) 4
  have hbd (k : ℕ) : ∫⁻ x, ENNReal.ofReal (‖D x‖ ^ 4) ∂μ k ≤
      ENNReal.ofReal (‖u‖ ^ 4 * M) := by
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (‖u‖ ^ 4 * ‖x‖ ^ 4) ∂μ k :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hn x)
      _ = ENNReal.ofReal (‖u‖ ^ 4) * ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 4) ∂μ k := by
        simp_rw [ENNReal.ofReal_mul (pow_nonneg (norm_nonneg u) 4)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (‖u‖ ^ 4 * M) := by
        rw [ENNReal.ofReal_mul (pow_nonneg (norm_nonneg u) 4)]
        exact mul_le_mul_right (hb k) _
  have hm := SFLean.Normal.node_n12b SFLean.Normal.node_n12 μ (fun _ => D) ν D
    (TendstoInDistribution.continuous_comp (g := D) hD hi)
    (‖u‖ ^ 4 * M) (by positivity) hbd
  have hfirst := hm.1 0
  have hsecond := hm.2 0 0
  simp only [D, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, ↓reduceIte, mul_one,
    ← pow_two] at hfirst hsecond
  have hν : MemLp (fun x : R3 => inner ℝ u x) 2 ν :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr hsecond.1
  have hμ (k : ℕ) : MemLp (fun x : R3 => inner ℝ u x) 2 (μ k) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr (hsecond.2.1 k)
  refine ⟨hν, ?_⟩
  simpa only [ProbabilityTheory.variance_eq_sub hν,
    ProbabilityTheory.variance_eq_sub (hμ _), Pi.pow_apply] using
    hsecond.2.2.sub (hfirst.2.2.pow 2)

end SFLean.Full.W.LTX040
