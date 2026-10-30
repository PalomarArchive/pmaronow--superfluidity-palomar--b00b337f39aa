module

public import Mathlib

@[expose] public section

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology

namespace SFLean.Full.W.UFK19S

theorem clampedContinuous_of_increment
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (P Q : ℝ → H →L[ℂ] H) (M : ℝ) (hM : 0 ≤ M)
    (hQzero : Q 0 = 1) (hQcont : ∀ g, Continuous (fun t : ℝ => Q (max 0 t) g))
    (hstep : ∀ (s t : ℝ), 0 ≤ s → 0 ≤ t → ∀ g,
      ‖P (s+t) g - P s g‖ ≤ Real.exp (M*s) *
        (‖Q t g - g‖ + (Real.exp (M*t)-1) * ‖g‖))
    (g : H) : Continuous (fun t : ℝ => P (max 0 t) g) := by
  apply continuous_iff_continuousAt.mpr
  intro t₀
  let a := max 0 t₀
  let d (t : ℝ) := |max 0 t - a|
  have ha : 0 ≤ a := le_max_left _ _
  have hd : Continuous d := by dsimp [d]; fun_prop
  have hd₀ : d t₀ = 0 := by simp [d, a]
  have hdist : Tendsto d (𝓝 t₀) (𝓝 0) := hd₀ ▸ hd.continuousAt.tendsto
  have hnear : Tendsto (fun t : ℝ => ‖Q (d t) g - g‖) (𝓝 t₀) (𝓝 0) := by
    have h := (hQcont g).continuousAt.tendsto (x := 0)
    have h' : Tendsto (fun t : ℝ => Q (max 0 t) g) (𝓝 0) (𝓝 g) := by
      simpa [hQzero] using h
    have h'' := ((h'.comp hdist).sub_const g).norm
    have hmax (t : ℝ) : max 0 (d t) = d t := max_eq_right (abs_nonneg _)
    simpa only [Function.comp_def, hmax, sub_self, norm_zero] using h''
  have hexp : Tendsto (fun t : ℝ => (Real.exp (M*d t)-1) * ‖g‖) (𝓝 t₀) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => (Real.exp (M*d t)-1) * ‖g‖) := by fun_prop
    simpa [hd₀] using hc.continuousAt.tendsto (x := t₀)
  let C := Real.exp (M*(a+1))
  have hmajor : Tendsto (fun t : ℝ => C *
      (‖Q (d t) g - g‖ + (Real.exp (M*d t)-1) * ‖g‖)) (𝓝 t₀) (𝓝 0) := by
    simpa using (hnear.add hexp).const_mul C
  have hup : ∀ᶠ t : ℝ in 𝓝 t₀, max 0 t ≤ a+1 := by
    have h : Continuous (fun t : ℝ => max 0 t) := by fun_prop
    exact (h.continuousAt.eventually_lt_const (by dsimp [a]; linarith)).mono fun _ ht => ht.le
  have hpoint : ∀ᶠ t : ℝ in 𝓝 t₀,
      ‖P (max 0 t) g - P a g‖ ≤ C *
        (‖Q (d t) g - g‖ + (Real.exp (M*d t)-1) * ‖g‖) := by
    filter_upwards [hup] with t ht
    have hdpos : 0 ≤ d t := abs_nonneg _
    have hn : 0 ≤ ‖Q (d t) g - g‖ + (Real.exp (M*d t)-1) * ‖g‖ :=
      add_nonneg (norm_nonneg _) (mul_nonneg
        (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hM hdpos))) (norm_nonneg _))
    by_cases hside : a ≤ max 0 t
    · have hdval : d t = max 0 t - a := abs_of_nonneg (sub_nonneg.mpr hside)
      have hs := hstep a (d t) ha hdpos g
      rw [show a + d t = max 0 t by rw [hdval]; ring] at hs
      exact hs.trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith : a ≤ a+1) hM)) hn)
    · have hdval : d t = a - max 0 t := abs_of_neg (sub_neg.mpr (lt_of_not_ge hside)) |>.trans (by ring)
      have hs := hstep (max 0 t) (d t) (le_max_left _ _) hdpos g
      rw [show max 0 t + d t = a by rw [hdval]; ring, norm_sub_rev] at hs
      exact hs.trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hM)) hn)
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hpoint hmajor

end SFLean.Full.W.UFK19S
