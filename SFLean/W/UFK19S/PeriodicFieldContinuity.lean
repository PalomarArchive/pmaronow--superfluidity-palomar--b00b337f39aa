module

public import SFLean.W.UFK19S.OperatorComparison
public import SFLean.W.UFK19S.ContinuityCriterion
public import SFLean.Full.Contrib.UFK19S.MixedIncrement

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.UFK19S

open Operators Contrib.BHYP Contrib.HFKA05

theorem periodicField_tendsto_zero
    (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length)
    (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L)) (hG : IsOpen G)
    (hzero : Contrib.HFKA.periodicZeroEnergy ι L κ G)
    (V : Periodic ι L → ℝ) (hV : Measurable V) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ x, |V x| ≤ M)
    (P : ℝ → physicalSpace (periodicFormDomain ι L G) →L[ℂ]
      physicalSpace (periodicFormDomain ι L G))
    (hP : KernelPairingStatement (periodicLaw ι L) (periodicFormDomain ι L G)
      (periodicKernel ι L κ G V) P)
    (hend : ∀ t, t ≤ 0 → P t = 1)
    (g : physicalSpace (periodicFormDomain ι L G)) :
    Tendsto (fun t : ℝ => P (max 0 t) g) (𝓝 0) (𝓝 g) := by
  obtain ⟨Q, hQ, hid, _, hcont, _, hb, _⟩ := hzero
  have hbQ : ∀ t, 0 ≤ t → ∀ f, ‖Q t f‖ ≤ ‖f‖ := by
    intro t ht f
    simpa using hb t ht f
  have hc : ∀ t : ℝ, ‖P (max 0 t) g - Q (max 0 t) g‖ ≤
      (Real.exp (M * max 0 t)-1) * ‖g‖ := by
    intro t
    by_cases ht : 0 < t
    · rw [max_eq_right ht.le]
      exact periodicField_comparison ι L κ hκ G hG V hV M hM hbound P Q hP hQ hbQ t ht g
    · simp [max_eq_left (le_of_not_gt ht), hend 0 le_rfl, hid]
  have hbound₀ : Tendsto (fun t : ℝ => (Real.exp (M * max 0 t)-1) * ‖g‖)
      (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun t : ℝ => (Real.exp (M * max 0 t)-1) * ‖g‖) := by fun_prop
    simpa using h.continuousAt.tendsto (x := 0)
  have hdiff : Tendsto (fun t : ℝ => P (max 0 t) g - Q (max 0 t) g) (𝓝 0) (𝓝 0) :=
    squeeze_zero_norm hc hbound₀
  have hbase : Tendsto (fun t : ℝ => Q (max 0 t) g) (𝓝 0) (𝓝 g) := by
    simpa [hid] using (hcont g).continuousAt.tendsto (x := 0)
  simpa only [sub_add_cancel, zero_add] using hdiff.add hbase

theorem PeriodicFieldContinuityStatement_of_residuals
    (hmixed : Contrib.UFK19S.PeriodicMixedIncrementStatement) :
    Contrib.UFK.PeriodicFieldContinuityStatement := by
  intro ι _ _ L κ hκ G hG hzero V hV M hM hbound P hP hend g
  have hz := hzero
  obtain ⟨Q, hQ, hid, _, hcont, _, hb, _⟩ := hzero
  have hbQ : ∀ t, 0 ≤ t → ∀ f, ‖Q t f‖ ≤ ‖f‖ := by
    intro t ht f
    simpa using hb t ht f
  have hcomp := periodicField_comparison ι L κ hκ G hG V hV M hM hbound P Q hP hQ hbQ
  have hbP : ∀ t, 0 ≤ t → ∀ f, ‖P t f‖ ≤ Real.exp (M*t) * ‖f‖ := by
    intro t ht f
    rcases eq_or_lt_of_le ht with rfl | htpos
    · simp [hend 0 le_rfl]
    · calc
        _ ≤ ‖P t f - Q t f‖ + ‖Q t f‖ := norm_le_norm_sub_add _ _
        _ ≤ (Real.exp (M*t)-1) * ‖f‖ + ‖f‖ := add_le_add (hcomp t htpos f) (hbQ t ht f)
        _ = _ := by ring
  have hm : ∀ (s t : ℝ), 0 < s → 0 < t → ∀ f,
      ‖P (s+t) f - P s (Q t f)‖ ≤ Real.exp (M*s) * (Real.exp (M*t)-1) * ‖f‖ := by
    intro s t hs ht f
    have hc : 0 ≤ Real.exp (M*t)-1 :=
      sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hM ht.le))
    apply norm_le_of_inner_bound _ _
      (mul_nonneg (mul_nonneg (Real.exp_nonneg _) hc) (norm_nonneg _))
    intro v
    rw [inner_sub_right, (hP (s+t) (add_pos hs ht) f v).2, (hP s hs (Q t f) v).2]
    exact hmixed ι L κ hκ G hG hz V hV M hM hbound Q hQ s t hs ht f v
      (hP (s+t) (add_pos hs ht) f v).1 (hP s hs (Q t f) v).1
  apply clampedContinuous_of_increment P Q M hM hid hcont ?_ g
  intro s t hs ht f
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp [hid]
  · rcases eq_or_lt_of_le hs with rfl | hspos
    · rw [zero_add, hend 0 le_rfl]
      simp only [one_apply_eq_self, mul_zero, Real.exp_zero, one_mul]
      calc
        ‖P t f - f‖ ≤ ‖P t f - Q t f‖ + ‖Q t f - f‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le (P t f - Q t f) (Q t f - f)
        _ ≤ (Real.exp (M*t)-1) * ‖f‖ + ‖Q t f - f‖ :=
          add_le_add (hcomp t htpos f) le_rfl
        _ = _ := by ring
    · have heq : P (s+t) f - P s f =
          (P (s+t) f - P s (Q t f)) + P s (Q t f - f) := by
        rw [map_sub]
        abel
      rw [heq]
      calc
        _ ≤ ‖P (s+t) f - P s (Q t f)‖ + ‖P s (Q t f - f)‖ := norm_add_le _ _
        _ ≤ Real.exp (M*s) * (Real.exp (M*t)-1) * ‖f‖ +
            Real.exp (M*s) * ‖Q t f - f‖ := add_le_add (hm s t hspos htpos f) (hbP s hs _)
        _ = _ := by ring

end SFLean.Full.W.UFK19S
