module

public import SFLean.W.AFD38.Averages

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.AFD38

theorem shell_linear_average (f g : ℝ → ℝ) (c₁ c₂ c₃ c₄ L R : ℝ)
    (hf : Integrable f shellLaw) (hg : Integrable g shellLaw)
    (hbound : ∀ h : ℝ, 0 ≤ h →
      c₁*f h + c₂*(if 8 ≤ h then L else 0) - c₃*g h - c₄*(h+4)^3 ≤ R) :
    c₁*(∫ h, f h ∂shellLaw) + c₂*(Real.exp (-8)*L) -
      c₃*(∫ h, g h ∂shellLaw) - c₄*shellMoment ≤ R := by
  have := shellLaw_probability
  have hcut : Integrable (fun h : ℝ => if 8 ≤ h then L else 0) shellLaw := by
    simpa only [ite_mul, one_mul, zero_mul] using
      (cutoff_integrable shellLaw (fun h : ℝ => 8 ≤ h)
        (measurableSet_le measurable_const measurable_id)).mul_const L
  have ht : (∫ h : ℝ, (if 8 ≤ h then L else 0) ∂shellLaw) = Real.exp (-8)*L := by
    calc
      _ = (∫ h : ℝ, (if 8 ≤ h then 1 else 0 : ℝ) ∂shellLaw)*L := by
        rw [← integral_mul_const]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun h => by dsimp only; split_ifs <;> simp
      _ = _ := by rw [shell_tail_closed]; norm_num
  have h₁ := hf.const_mul c₁
  have h₂ := hcut.const_mul c₂
  have h₃ := hg.const_mul c₃
  have h₄ := shell_moment_integrable.const_mul c₄
  have hadd : Integrable (fun h => c₁*f h + c₂*(if 8 ≤ h then L else 0)) shellLaw :=
    h₁.add h₂
  have hsub : Integrable (fun h => c₁*f h + c₂*(if 8 ≤ h then L else 0) - c₃*g h) shellLaw :=
    hadd.sub h₃
  have hleft : Integrable
      (fun h => c₁*f h + c₂*(if 8 ≤ h then L else 0) - c₃*g h - c₄*(h+4)^3)
      shellLaw := ((h₁.add h₂).sub h₃).sub h₄
  have hpoint : ∀ᵐ h ∂shellLaw,
      c₁*f h + c₂*(if 8 ≤ h then L else 0) - c₃*g h - c₄*(h+4)^3 ≤ R := by
    filter_upwards [shellLaw_positive] with h hh
    exact hbound h hh.le
  have hmean := integral_mono_ae hleft (integrable_const R) hpoint
  rw [integral_sub hsub h₄, integral_sub hadd h₃, integral_add h₁ h₂] at hmean
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul] at hmean
  rw [ht] at hmean
  exact hmean

end SFLean.Full.W.AFD38
