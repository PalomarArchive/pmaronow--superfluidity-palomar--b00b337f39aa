module

public import SFLean.W.MGX020.LevelSymmetry

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX020

open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem tendsto_integral_pairing_of_L2 {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (n : R3) (g : α → ℂ) (f : ℕ → α → R3) (F : α → R3)
    (hg : MemLp g 2 μ) (hm : ∀ m, AEStronglyMeasurable (f m) μ)
    (hF : AEStronglyMeasurable F μ)
    (hf : ∀ m, Integrable (fun x => (inner ℝ n (f m x) : ℂ) * g x) μ)
    (hlim : Tendsto (fun m => eLpNorm (fun x => f m x - F x) 2 μ)
      atTop (𝓝 0)) :
    Tendsto (fun m => ∫ x, (inner ℝ n (f m x) : ℂ) * g x ∂μ)
      atTop (𝓝 (∫ x, (inner ℝ n (F x) : ℂ) * g x ∂μ)) := by
  have hp : Tendsto (fun m => eLpNorm
      (fun x => (inner ℝ n (f m x - F x) : ℂ)) 2 μ) atTop (𝓝 0) := by
    have hb : Tendsto (fun m => ENNReal.ofReal ‖n‖ *
        eLpNorm (fun x => f m x - F x) 2 μ) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul
        (a := ENNReal.ofReal ‖n‖) hlim (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun _ => zero_le) (fun m => ?_)
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (aestronglyMeasurable_const.inner ((hm m).sub hF)))
    exact Eventually.of_forall fun x => by
      simpa only [Complex.norm_real, Pi.sub_apply] using norm_inner_le_norm n (f m x - F x)
  apply tendsto_integral_of_L1' (fun x => (inner ℝ n (F x) : ℂ) * g x)
    (Eventually.of_forall hf)
  have hb : Tendsto (fun m => eLpNorm g 2 μ * eLpNorm
      (fun x => (inner ℝ n (f m x - F x) : ℂ)) 2 μ) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hp (Or.inr hg.eLpNorm_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun _ => zero_le) (fun m => ?_)
  have heq : (fun x => (inner ℝ n (f m x) : ℂ) * g x) -
      (fun x => (inner ℝ n (F x) : ℂ) * g x) =
      g • (fun x => (inner ℝ n (f m x - F x) : ℂ)) := by
    funext x
    change (inner ℝ n (f m x) : ℂ) * g x - (inner ℝ n (F x) : ℂ) * g x =
      g x * (inner ℝ n (f m x - F x) : ℂ)
    rw [inner_sub_right, Complex.ofReal_sub]
    ring
  rw [heq]
  exact eLpNorm_smul_le_mul_eLpNorm_of_pos (p := 2) (q := 2) zero_lt_one

theorem increment_endpoint_orthogonality (m : ℕ) (n : R3) (g : R3 → ℂ)
    (hg : MemLp (fun ξ => g (seriesPath ξ oneTime)) 2 noise3Law) :
    Integrable (fun ξ => (inner ℝ n (areaIncrement m 0 (seriesPath ξ)) : ℂ) *
      g (seriesPath ξ oneTime)) noise3Law ∧
    (∫ ξ, (inner ℝ n (areaIncrement m 0 (seriesPath ξ)) : ℂ) *
      g (seriesPath ξ oneTime) ∂noise3Law) = 0 := by
  let f := fun ξ => (inner ℝ n (areaIncrement m 0 (seriesPath ξ)) : ℂ) *
    g (seriesPath ξ oneTime)
  have hf : Integrable f noise3Law :=
    ((increment_moments m).1.const_inner n).ofReal.integrable_mul hg
  refine ⟨hf, ?_⟩
  have hp := flipLevel_preserving m
  have hi := integral_map hp.aemeasurable (hp.map_eq.symm ▸ hf.aestronglyMeasurable)
  rw [hp.map_eq] at hi
  have heq : (fun ξ => f (flipLevel m ξ)) =ᵐ[noise3Law] (fun ξ => -f ξ) := by
    filter_upwards [flipLevel_increment m] with ξ hξ
    simp only [f, hξ, flipLevel_endpoint, inner_neg_right, Complex.ofReal_neg, neg_mul]
  have hz : (∫ ξ, f ξ ∂noise3Law) = -(∫ ξ, f ξ ∂noise3Law) :=
    hi.trans ((integral_congr_ae heq).trans (integral_neg _))
  change (∫ ξ, f ξ ∂noise3Law) = 0
  linear_combination (1/2 : ℂ) * hz

theorem polygon_endpoint_orthogonality (m : ℕ) (n : R3) (g : R3 → ℂ)
    (hg : MemLp (fun ξ => g (seriesPath ξ oneTime)) 2 noise3Law) :
    Integrable (fun ξ => (inner ℝ n (singleLeftSum m 0 (seriesPath ξ)) : ℂ) *
      g (seriesPath ξ oneTime)) noise3Law ∧
    (∫ ξ, (inner ℝ n (singleLeftSum m 0 (seriesPath ξ)) : ℂ) *
      g (seriesPath ξ oneTime) ∂noise3Law) = 0 := by
  induction m with
  | zero =>
      have hz (ξ : Noise3) : singleLeftSum 0 0 (seriesPath ξ) = 0 :=
        ARW053.singleLeftSum_zero _ (ARW053.seriesPath_zero OAIBridge.gaussian_series ξ)
      simp only [hz, inner_zero_right, Complex.ofReal_zero, zero_mul]
      exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
  | succ m ih =>
      have hs := increment_endpoint_orthogonality m n g hg
      have heq : (fun ξ => (inner ℝ n (singleLeftSum (m+1) 0 (seriesPath ξ)) : ℂ) *
          g (seriesPath ξ oneTime)) =
          (fun ξ => (inner ℝ n (singleLeftSum m 0 (seriesPath ξ)) : ℂ) *
            g (seriesPath ξ oneTime)) +
          (fun ξ => (inner ℝ n (areaIncrement m 0 (seriesPath ξ)) : ℂ) *
            g (seriesPath ξ oneTime)) := by
        funext ξ
        simp only [Pi.add_apply, areaIncrement, inner_sub_right, Complex.ofReal_sub]
        ring
      rw [heq]
      exact ⟨ih.1.add hs.1, by rw [integral_add' ih.1 hs.1, ih.2, hs.2, add_zero]⟩

theorem noise_endpoint_orthogonality (n : R3) (g : R3 → ℂ)
    (hg : MemLp (fun ξ => g (seriesPath ξ oneTime)) 2 noise3Law) :
    Integrable (fun ξ => (inner ℝ n (singleArea 0 (seriesPath ξ)) : ℂ) *
      g (seriesPath ξ oneTime)) noise3Law ∧
    (∫ ξ, (inner ℝ n (singleArea 0 (seriesPath ξ)) : ℂ) *
      g (seriesPath ξ oneTime) ∂noise3Law) = 0 := by
  have hm := ARW053.measurable_seriesPath OAIBridge.gaussian_series
  have harea : MemLp (fun ξ => singleArea 0 (seriesPath ξ)) 2 noise3Law :=
    wiener_convergence.2.1.comp_of_map hm.aemeasurable
  refine ⟨(harea.const_inner n).ofReal.integrable_mul hg, ?_⟩
  have hnorm (m : ℕ) :
      eLpNorm (fun ξ => singleLeftSum m 0 (seriesPath ξ) - singleArea 0 (seriesPath ξ))
        2 noise3Law =
      eLpNorm (fun w => singleLeftSum m 0 w - singleArea 0 w) 2 wiener3 := by
    exact (eLpNorm_map_measure
      ((PATH007.continuous_singleLeftSum m 0).aestronglyMeasurable.sub
        wiener_convergence.2.1.aestronglyMeasurable) hm.aemeasurable).symm
  have hlim := tendsto_integral_pairing_of_L2 noise3Law n
    (fun ξ => g (seriesPath ξ oneTime))
    (fun m ξ => singleLeftSum m 0 (seriesPath ξ))
    (fun ξ => singleArea 0 (seriesPath ξ)) hg
    (fun m => ((PATH007.continuous_singleLeftSum m 0).measurable.comp hm).aestronglyMeasurable)
    harea.aestronglyMeasurable (fun m => (polygon_endpoint_orthogonality m n g hg).1)
    (by simpa only [hnorm] using wiener_convergence.2.2)
  apply tendsto_nhds_unique hlim
  simpa only [(polygon_endpoint_orthogonality _ n g hg).2] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))

end SFLean.Full.W.MGX020
