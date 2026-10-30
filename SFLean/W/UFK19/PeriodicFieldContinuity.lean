module

public import SFLean.Full.Contrib.UFK19.Residuals

@[expose] public section

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology

namespace SFLean.Full.W.UFK19

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA05
open SFLean.Full.Contrib.UFK19

theorem clampedSemigroupContinuous
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : ℝ → H →L[ℂ] H) (M : ℝ) (hM : 0 ≤ M)
    (hid : P 0 = 1)
    (hsg : ∀ s t, 0 ≤ s → 0 ≤ t → P (s + t) = (P s).comp (P t))
    (hzero : ∀ g, Tendsto (fun t : ℝ => P (max 0 t) g) (𝓝 0) (𝓝 g))
    (hbound : ∀ t, 0 ≤ t → ∀ g, ‖P t g‖ ≤ Real.exp (M*t) * ‖g‖)
    (g : H) : Continuous (fun t : ℝ => P (max 0 t) g) := by
  apply continuous_iff_continuousAt.mpr
  intro t₀
  by_cases ht₀ : t₀ < 0
  · have hconst : ∀ᶠ t : ℝ in 𝓝 t₀, P (max 0 t) g = g := by
      filter_upwards [eventually_lt_nhds ht₀] with t ht
      rw [max_eq_left ht.le, hid]
      rfl
    have hval : P (max 0 t₀) g = g := by rw [max_eq_left ht₀.le, hid]; rfl
    change Tendsto (fun t : ℝ => P (max 0 t) g) (𝓝 t₀) (𝓝 (P (max 0 t₀) g))
    rw [hval]
    exact tendsto_const_nhds.congr' (hconst.mono fun t ht => ht.symm)
  · by_cases ht₀eq : t₀ = 0
    · subst t₀
      simpa [ContinuousAt, hid] using hzero g
    · have ht₀pos : 0 < t₀ := lt_of_le_of_ne (le_of_not_gt ht₀) (Ne.symm ht₀eq)
      rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero, max_eq_right ht₀pos.le]
      have hr : Tendsto (fun t : ℝ => |t - t₀|) (𝓝 t₀) (𝓝 0) := by
        have hc : Continuous (fun t : ℝ => |t - t₀|) := by fun_prop
        simpa using hc.continuousAt.tendsto (x := t₀)
      have hnear : Tendsto
          (fun t : ℝ => ‖P (max 0 (|t - t₀|)) g - g‖) (𝓝 t₀) (𝓝 0) := by
        have h := (hzero g).comp hr
        have h' := (h.sub (tendsto_const_nhds (x := g))).norm
        simpa only [Function.comp_def, sub_self, norm_zero] using h'
      let C : ℝ := ‖P t₀‖ + Real.exp (M * (t₀ + 1))
      have hC : 0 ≤ C := by
        dsimp [C]
        positivity
      have hpos : ∀ᶠ t : ℝ in 𝓝 t₀, 0 < t := eventually_gt_nhds ht₀pos
      have hup : ∀ᶠ t : ℝ in 𝓝 t₀, t ≤ t₀ + 1 := by
        filter_upwards [eventually_lt_nhds (show t₀ < t₀ + 1 by linarith)] with t ht
        exact ht.le
      have hpoint : ∀ᶠ t : ℝ in 𝓝 t₀,
          ‖P (max 0 t) g - P t₀ g‖ ≤ C * ‖P (max 0 (|t - t₀|)) g - g‖ := by
        filter_upwards [hpos, hup] with t ht htt
        by_cases hside : t₀ ≤ t
        · have hs : 0 ≤ t - t₀ := sub_nonneg.mpr hside
          have hsum : t₀ + (t - t₀) = t := by ring
          have hevol := hsg t₀ (t - t₀) ht₀pos.le hs
          have hevol' : P t = (P t₀).comp (P (t - t₀)) := by
            simpa [hsum] using hevol
          have hdiff : P t g - P t₀ g = P t₀ (P (t - t₀) g - g) := by
            calc
              P t g - P t₀ g = P t₀ (P (t - t₀) g) - P t₀ g := by
                rw [hevol', ContinuousLinearMap.comp_apply]
              _ = P t₀ (P (t - t₀) g - g) := by rw [map_sub]
          rw [max_eq_right ht.le, abs_of_nonneg hs, max_eq_right hs]
          calc
            _ = ‖P t₀ (P (t - t₀) g - g)‖ := by rw [hdiff]
            _ ≤ ‖P t₀‖ * ‖P (t - t₀) g - g‖ := (P t₀).le_opNorm _
            _ ≤ C * ‖P (t - t₀) g - g‖ := by
              apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
              dsimp [C]
              linarith [Real.exp_nonneg (M * (t₀ + 1))]
        · have hside' : t < t₀ := lt_of_not_ge hside
          have hs : 0 ≤ t₀ - t := sub_nonneg.mpr hside'.le
          have hsum : t + (t₀ - t) = t₀ := by ring
          have hevol := hsg t (t₀ - t) ht.le hs
          have hevol' : P t₀ = (P t).comp (P (t₀ - t)) := by
            simpa [hsum] using hevol
          have heq : P t₀ g = P t (P (t₀ - t) g) := by
            rw [hevol', ContinuousLinearMap.comp_apply]
          have hdiff : P t g - P t₀ g = P t (g - P (t₀ - t) g) := by
            rw [heq]
            rw [← map_sub]
          rw [max_eq_right ht.le, abs_sub_comm, abs_of_nonneg hs, max_eq_right hs]
          have hexp : Real.exp (M*t) ≤ Real.exp (M*(t₀+1)) := by
            apply Real.exp_le_exp.mpr
            exact mul_le_mul_of_nonneg_left htt hM
          calc
            _ = ‖P t (g - P (t₀ - t) g)‖ := by rw [hdiff]
            _ ≤ Real.exp (M*t) * ‖g - P (t₀ - t) g‖ := hbound t ht.le _
            _ ≤ Real.exp (M*(t₀+1)) * ‖g - P (t₀ - t) g‖ :=
              mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
            _ ≤ C * ‖g - P (t₀ - t) g‖ := by
              apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
              dsimp [C]
              linarith [norm_nonneg (P t₀)]
            _ = C * ‖P (t₀ - t) g - g‖ := by rw [norm_sub_rev]
      have hmajor : Tendsto
          (fun t : ℝ => C * ‖P (max 0 (|t - t₀|)) g - g‖) (𝓝 t₀) (𝓝 0) := by
        simpa [mul_comm] using hnear.mul_const C
      apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hpoint hmajor

theorem PeriodicFieldContinuityStatement_of_residuals
    (hsemi : PeriodicFieldSemigroupResidualStatement)
    (hzero : PeriodicFieldContinuityAtZeroResidualStatement)
    (hgrowth : PeriodicFieldGrowthResidualStatement) :
    SFLean.Full.Contrib.UFK.PeriodicFieldContinuityStatement := by
  intro ι _ _ L κ _ G _ _ V _ M hM _ P hpair hend g
  have hid : P 0 = 1 := hend 0 le_rfl
  have hsem := hsemi ι L κ G V P hpair hend
  have hzero' := hzero ι L κ G V P hpair hend
  have hgrowth' := hgrowth ι L κ G V M P hpair hend
  exact clampedSemigroupContinuous P M hM hid hsem (hzero' ·) hgrowth' g

end SFLean.Full.W.UFK19
