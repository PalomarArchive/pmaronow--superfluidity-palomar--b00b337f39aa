module

public import SFLean.Full.Entropy.Relative
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.ENW018

open SFLean.Full.Entropy

def relativeDensity (p q t : ℝ) : ℝ :=
  t / (1 + t)^2 * ((p - q)^2 / (p + t*q))

def relativePrimitive (p q t : ℝ) : ℝ :=
  -p * Real.log ((p + t*q) / (1+t)) + (p-q)/(1+t)

theorem relativeDensity_nonneg {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ht : 0 ≤ t) : 0 ≤ relativeDensity p q t := by
  unfold relativeDensity
  positivity

theorem relativeIntegrand_eq {p q t : ℝ} (ht : 0 ≤ t) :
    relativeKernel t * scalarResolvent p q t = ENNReal.ofReal (relativeDensity p q t) := by
  unfold relativeKernel scalarResolvent relativeDensity
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    simp
  · exact (ENNReal.ofReal_mul (div_nonneg ht (sq_nonneg _))).symm

theorem relativePrimitive_deriv {p q t : ℝ} (hp : 0 < p) (hq : 0 < q) (ht : 0 ≤ t) :
    HasDerivAt (relativePrimitive p q) (relativeDensity p q t) t := by
  have h1 : 1+t ≠ 0 := ne_of_gt (by linarith)
  have h2 : p+t*q ≠ 0 := ne_of_gt (by positivity)
  have hd := (((hasDerivAt_id t).mul_const q).const_add p).div
    ((hasDerivAt_id t).const_add 1) h1
  have hl := (hd.log (div_ne_zero h2 h1)).const_mul (-p)
  have hr := (hasDerivAt_const t (p-q)).div ((hasDerivAt_id t).const_add 1) h1
  convert hl.add hr using 1
  · rfl
  · dsimp [relativeDensity]
    field_simp [h1, h2]
    ring

theorem relativePrimitive_tendsto (p : ℝ) {q : ℝ} (hq : 0 < q) :
    Tendsto (relativePrimitive p q) atTop (𝓝 (-p * Real.log q)) := by
  have hdiv : Tendsto (fun t : ℝ => (p-q)/(1+t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_const_nhds.add_atTop tendsto_id)
  have hratio : Tendsto (fun t : ℝ => (p+t*q)/(1+t)) atTop (𝓝 q) := by
    have h := hdiv.const_add q
    simp only [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    have hn : 1+t ≠ 0 := ne_of_gt (by linarith)
    field_simp [hn]
    ring
  have hlog := (Real.continuousAt_log hq.ne').tendsto.comp hratio
  have h := (hlog.const_mul (-p)).add hdiv
  convert h using 1
  · rfl
  · simp

theorem relative_lintegral_of_integrable {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hi : Integrable (relativeDensity p q) (realLebesgue.restrict (Ioi 0))) :
    (∫⁻ t in Ioi 0, relativeKernel t * scalarResolvent p q t ∂realLebesgue) =
      ENNReal.ofReal (∫ t in Ioi 0, relativeDensity p q t ∂realLebesgue) := by
  have hn : 0 ≤ᵐ[realLebesgue.restrict (Ioi 0)] relativeDensity p q := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact relativeDensity_nonneg hp hq ht.le
  rw [ofReal_integral_eq_lintegral_ofReal hi hn]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact relativeIntegrand_eq ht.le

theorem scalar_relative_integral_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (∫⁻ t in Ioi 0, relativeKernel t * scalarResolvent p q t ∂realLebesgue) =
      ENNReal.ofReal (p * Real.log (p/q) + q-p) := by
  have hd : ∀ t ∈ Ici 0, HasDerivAt (relativePrimitive p q) (relativeDensity p q t) t :=
    fun t ht => relativePrimitive_deriv hp hq ht
  have hn : ∀ t ∈ Ioi 0, 0 ≤ relativeDensity p q t :=
    fun t ht => relativeDensity_nonneg hp.le hq.le ht.le
  have hl := relativePrimitive_tendsto p hq
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd hn hl
  have hv : (∫ t in Ioi 0, relativeDensity p q t ∂realLebesgue) =
      -p * Real.log q - relativePrimitive p q 0 :=
    integral_Ioi_of_hasDerivAt_of_nonneg' hd hn hl
  rw [relative_lintegral_of_integrable hp.le hq.le hi, hv]
  congr 1
  simp only [relativePrimitive, zero_mul, add_zero, div_one]
  rw [Real.log_div hp.ne' hq.ne']
  ring

theorem scalar_relative_integral_zero_left {q : ℝ} (hq : 0 ≤ q) :
    (∫⁻ t in Ioi 0, relativeKernel t * scalarResolvent 0 q t ∂realLebesgue) =
      ENNReal.ofReal q := by
  have hd : ∀ t ∈ Ici (0:ℝ), HasDerivAt (fun t => -q/(1+t)) (q/(1+t)^2) t := by
    intro t ht
    change 0 ≤ t at ht
    convert (hasDerivAt_const t (-q)).div ((hasDerivAt_id t).const_add 1)
      (ne_of_gt (by linarith : 0 < 1+t)) using 1
    · rfl
    · simp
  have hn : ∀ t ∈ Ioi (0:ℝ), 0 ≤ q/(1+t)^2 := by intros; positivity
  have hl : Tendsto (fun t : ℝ => -q/(1+t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_const_nhds.add_atTop tendsto_id)
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd hn hl
  have hv : (∫ t in Ioi 0, q/(1+t)^2 ∂realLebesgue) = q := by
    simpa [realLebesgue] using integral_Ioi_of_hasDerivAt_of_nonneg' hd hn hl
  calc
    _ = ∫⁻ t in Ioi 0, ENNReal.ofReal (q/(1+t)^2) ∂realLebesgue := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [relativeIntegrand_eq ht.le]
      congr 1
      by_cases hq0 : q = 0
      · simp [relativeDensity, hq0]
      · dsimp [relativeDensity]
        have ht0 : t ≠ 0 := ne_of_gt ht
        field_simp [hq0, ht0]
        ring
    _ = ENNReal.ofReal (∫ t in Ioi 0, q/(1+t)^2 ∂realLebesgue) := by
      apply (ofReal_integral_eq_lintegral_ofReal hi _).symm
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hn t ht
    _ = _ := by rw [hv]

theorem scalar_relative_integral_zero_right {p : ℝ} (hp : 0 < p) :
    (∫⁻ t in Ioi 0, relativeKernel t * scalarResolvent p 0 t ∂realLebesgue) = ⊤ := by
  have heq : (∫⁻ t in Ioi 0, relativeKernel t * scalarResolvent p 0 t ∂realLebesgue) =
      ∫⁻ t in Ioi 0, ENNReal.ofReal (relativeDensity p 0 t) ∂realLebesgue := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact relativeIntegrand_eq ht.le
  rw [heq]
  by_contra h
  have hn : 0 ≤ᵐ[realLebesgue.restrict (Ioi 0)] relativeDensity p 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact relativeDensity_nonneg hp.le le_rfl ht.le
  have hm : AEStronglyMeasurable (relativeDensity p 0) (realLebesgue.restrict (Ioi 0)) := by
    unfold relativeDensity
    fun_prop
  have hf : IntegrableOn (relativeDensity p 0) (Ioi 0) realLebesgue :=
    ⟨hm, (hasFiniteIntegral_iff_ofReal hn).mpr (lt_top_iff_ne_top.mpr h)⟩
  have hf1 : Integrable (fun t => 4/p * relativeDensity p 0 t)
      (realLebesgue.restrict (Ioi 1)) :=
    (hf.mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1))).const_mul _
  have hinv : IntegrableOn (fun t : ℝ => t⁻¹) (Ioi 1) realLebesgue := by
    apply hf1.mono_nonneg
    · fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact inv_nonneg.mpr (le_of_lt (lt_trans zero_lt_one ht))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      change 1 < t at ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      have ht1 : 0 < 1+t := by linarith
      have hb : t⁻¹ ≤ 4*t/(1+t)^2 := by
        rw [inv_eq_one_div]
        apply (div_le_div_iff₀ ht0 (sq_pos_of_pos ht1)).mpr
        nlinarith [sq_nonneg (t-1)]
      have he : 4/p * relativeDensity p 0 t = 4*t/(1+t)^2 := by
        dsimp [relativeDensity]
        field_simp [hp.ne']
        ring
      rw [he]
      exact hb
  exact not_integrableOn_Ioi_inv hinv

theorem ScalarRelativeIntegralStatement_holds :
    SFLean.Full.Entropy.ScalarRelativeIntegralStatement := by
  intro p q hp hq
  by_cases hp0 : p = 0
  · subst p
    simpa [scalarRelative] using (scalar_relative_integral_zero_left hq).symm
  · by_cases hq0 : q = 0
    · subst q
      simpa [scalarRelative, hp0] using
        (scalar_relative_integral_zero_right (lt_of_le_of_ne hp (Ne.symm hp0))).symm
    · simpa [scalarRelative, hp0, hq0] using
        (scalar_relative_integral_pos (lt_of_le_of_ne hp (Ne.symm hp0))
          (lt_of_le_of_ne hq (Ne.symm hq0))).symm

end SFLean.Full.W.ENW018
