module

public import SFLean.W.MGX047.Taylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX047

def fullRemainder (φ v q : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (φ : ℂ) - (v : ℂ)) -
    (1 - Complex.I * (φ : ℂ) - (φ : ℂ)^2/2 - (q : ℂ))

theorem norm_fullRemainder_sub_phase_le (φ v q : ℝ) (hv : |v| ≤ 1) :
    ‖fullRemainder φ v q - phaseRemainder φ‖ ≤ v^2 + |v| * |φ| + |q-v| := by
  have he : ‖Complex.exp (-Complex.I * (φ : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  have h1 : ‖Complex.exp (-(v : ℂ)) - 1 + (v : ℂ)‖ ≤ v^2 := by
    have h := Complex.norm_exp_sub_one_sub_id_le (x := -(v : ℂ)) (by simpa using hv)
    simpa only [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs] using h
  have h2 : ‖(1 : ℂ) - Complex.exp (-Complex.I * (φ : ℂ))‖ ≤ |φ| := by
    simpa only [Complex.ofReal_neg, mul_neg, neg_mul, norm_sub_rev, Real.norm_eq_abs,
      abs_neg] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := -φ))
  have hid : fullRemainder φ v q - phaseRemainder φ =
      Complex.exp (-Complex.I * (φ : ℂ)) * (Complex.exp (-(v : ℂ))-1+(v : ℂ)) +
      (v : ℂ) * (1-Complex.exp (-Complex.I * (φ : ℂ))) + ((q-v : ℝ) : ℂ) := by
    unfold fullRemainder phaseRemainder
    rw [sub_eq_add_neg (-Complex.I * (φ : ℂ)) (v : ℂ), Complex.exp_add]
    push_cast
    ring
  rw [hid]
  calc
    _ ≤ ‖Complex.exp (-Complex.I * (φ : ℂ)) * (Complex.exp (-(v : ℂ))-1+(v : ℂ)) +
        (v : ℂ) * (1-Complex.exp (-Complex.I * (φ : ℂ)))‖ + ‖((q-v : ℝ) : ℂ)‖ := norm_add_le _ _
    _ ≤ (‖Complex.exp (-Complex.I * (φ : ℂ)) * (Complex.exp (-(v : ℂ))-1+(v : ℂ))‖ +
        ‖(v : ℂ) * (1-Complex.exp (-Complex.I * (φ : ℂ)))‖) + ‖((q-v : ℝ) : ℂ)‖ := by
      gcongr
      exact norm_add_le _ _
    _ ≤ _ := by
      simp only [norm_mul, he, one_mul, Complex.norm_real, Real.norm_eq_abs]
      gcongr

theorem norm_scaledRemainder_sub_phase_le (B P v φ : ℝ) (hB : 0 ≤ B)
    (hv : |v| ≤ B) {t : ℝ} (ht : 0 < t) (htB : t*B ≤ 1) :
    ‖t⁻¹ • (fullRemainder φ (t*v) (t*P) - phaseRemainder φ)‖ ≤
      t*B^2 + B*|φ| + |P-v| := by
  have hv1 : |t*v| ≤ 1 := by rw [abs_mul, abs_of_pos ht]; nlinarith
  have hv2 : v^2 ≤ B^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg v) hv 2
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
  calc
    _ ≤ t⁻¹ * ((t*v)^2 + |t*v| * |φ| + |t*P-t*v|) :=
      mul_le_mul_of_nonneg_left (norm_fullRemainder_sub_phase_le φ (t*v) (t*P) hv1)
        (inv_nonneg.mpr ht.le)
    _ = t*v^2 + |v| * |φ| + |P-v| := by
      rw [show t*P-t*v = t*(P-v) by ring, abs_mul, abs_mul, abs_of_pos ht]
      field_simp
    _ ≤ _ := by gcongr

theorem tendsto_scaledFullRemainder (a b P B : ℝ) (hB : 0 ≤ B)
    (v : ℝ → ℝ) (hv : ∀ t, |v t| ≤ B) (hlim : Tendsto v (𝓝[>] 0) (𝓝 P)) :
    Tendsto (fun t : ℝ => t⁻¹ • fullRemainder (scaledPhase a b t) (t*v t) (t*P))
      (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hφ : Tendsto (scaledPhase a b) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (scaledPhase a b) := by unfold scaledPhase; fun_prop
    simpa only [scaledPhase, mul_zero, zero_mul, Real.sqrt_zero, add_zero] using
      (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have htB : ∀ᶠ t : ℝ in 𝓝[>] 0, t*B ≤ 1 :=
    (ht.mul_const B).eventually (gt_mem_nhds (by norm_num : (0 : ℝ)*B < 1)) |>.mono fun _ h => h.le
  have hmajor : Tendsto (fun t : ℝ => t*B^2 + B*|scaledPhase a b t| + |P-v t|)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((ht.mul_const (B^2)).add (hφ.abs.const_mul B)).add
      (((tendsto_const_nhds (x := P)).sub hlim).abs)
  have hdiff : Tendsto (fun t : ℝ =>
      t⁻¹ • (fullRemainder (scaledPhase a b t) (t*v t) (t*P) -
        phaseRemainder (scaledPhase a b t))) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hmajor
    filter_upwards [self_mem_nhdsWithin, htB] with t ht htB
    exact norm_scaledRemainder_sub_phase_le B P (v t) (scaledPhase a b t) hB (hv t) ht htB
  have h := hdiff.add (tendsto_scaledPhase_remainder a b)
  simpa only [← smul_add, sub_add_cancel, add_zero] using h

end SFLean.Full.W.MGX047
