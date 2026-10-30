module

-- Reused proof work from RTW053.
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators Classical

namespace SFLean.Full.Routes.Fix.Reuse.RTW053

theorem integrable_of_nonneg_bounded {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    {B : ℝ} (h0 : ∀ z, 0 ≤ f z) (hB : ∀ z, f z ≤ B) : Integrable f μ := by
  refine ⟨hf.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := B) ?_⟩
  filter_upwards [] with z
  simpa [Real.norm_eq_abs, abs_of_nonneg (h0 z)] using hB z

theorem finite_conditional_test_bound {Ω A : Type} [m : MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [DecidableEq A]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : MeasurableSpace Ω)
    (hF : F ≤ m) (Y : Ω → A) (hY : Measurable[m] Y) (f : A → Ω → ℝ)
    (hf : ∀ a, Measurable[F] (f a)) (hf0 : ∀ a z, 0 ≤ f a z)
    (B : ℝ) (hfB : ∀ a z, f a z ≤ B) (M : ℝ) (hsum : ∀ z, ∑ a, f a z ≤ M)
    (p : ℝ) (hp : 0 ≤ p)
    (hatom : ∀ a, ∀ᵐ z ∂μ,
      condExp F μ (fun w => if Y w = a then (1 : ℝ) else 0) z ≤ p) :
    ∀ᵐ z ∂μ, condExp F μ (fun w => f (Y w) w) z ≤ p*M := by
  let : MeasurableSpace Ω := m
  let I : A → Ω → ℝ := fun a w => if Y w = a then 1 else 0
  have hI a : Measurable[m] (I a) := by
    exact measurable_const.ite (hY (measurableSet_singleton a)) measurable_const
  have hi a : Integrable (I a) μ :=
    integrable_of_nonneg_bounded μ (hI a)
      (fun z => by simp only [I]; split <;> norm_num)
      (B := 1) (fun z => by simp only [I]; split <;> norm_num)
  have hfi a : Integrable (f a * I a) μ := by
    apply integrable_of_nonneg_bounded μ ((hf a).mono hF le_rfl |>.mul (hI a))
    · intro z
      exact mul_nonneg (hf0 a z) (by simp only [I]; split <;> norm_num)
    · intro z
      change f a z * (if Y z = a then 1 else 0) ≤ max B 0
      split <;> simp only [mul_one, mul_zero]
      · exact (hfB a z).trans (le_max_left _ _)
      · exact le_max_right _ _
  have heq : (fun w => f (Y w) w) = ∑ a, f a * I a := by
    funext w
    simp [I, Finset.sum_ite_eq', eq_comm]
  have hce := condExp_finsetSum (s := Finset.univ) (fun a _ => hfi a) F
  have hpull a := condExp_mul_of_stronglyMeasurable_left
    (hf a).stronglyMeasurable (hfi a) (hi a)
  have ha : ∀ᵐ z ∂μ, ∀ a, condExp F μ (I a) z ≤ p :=
    ae_all_iff.mpr hatom
  have hm : ∀ᵐ z ∂μ, ∀ a,
      condExp F μ (f a * I a) z = f a z * condExp F μ (I a) z :=
    ae_all_iff.mpr hpull
  rw [heq]
  filter_upwards [hce, ha, hm] with z hz hza hzm
  rw [hz]
  calc
    _ = ∑ a, f a z * condExp F μ (I a) z := by
      simp only [Finset.sum_apply]
      exact Finset.sum_congr rfl fun a _ => hzm a
    _ ≤ ∑ a, f a z * p :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hza a) (hf0 a z)
    _ = p * ∑ a, f a z := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ p*M := mul_le_mul_of_nonneg_left (hsum z) hp

theorem paired_conditional_bound {Ω : Type} [m : MeasurableSpace Ω]
    (μ : Measure Ω) (F : MeasurableSpace Ω) (g : ℕ → Ω → ℝ)
    (hgi : ∀ t, Integrable (g t) μ) (hg0 : ∀ t z, 0 ≤ g t z)
    (a b : ℕ) {D Q : ℝ} (hD : 1 ≤ D) (hQ : 0 ≤ Q)
    (hg : ∀ t ∈ ({a,b} : Finset ℕ), ∀ᵐ z ∂μ, condExp F μ (g t) z ≤ Q) :
    ∀ᵐ z ∂μ,
      condExp F μ (fun w => (∑ t ∈ ({a,b} : Finset ℕ), g t w)/D) z ≤ 2*Q := by
  let : MeasurableSpace Ω := m
  let S : Finset ℕ := {a,b}
  have hsum : Integrable (fun w => ∑ t ∈ S, g t w) μ :=
    integrable_finsetSum S (fun t _ => hgi t)
  have hle := condExp_mono (m := F) (hsum.div_const D) hsum
    (Filter.Eventually.of_forall fun w =>
      div_le_self (Finset.sum_nonneg fun t _ => hg0 t w) hD)
  have hlin : ∀ᵐ z ∂μ, condExp F μ (fun w => ∑ t ∈ S, g t w) z =
      ∑ t ∈ S, condExp F μ (g t) z := by
    have he : (fun w => ∑ t ∈ S, g t w) = ∑ t ∈ S, g t := by
      funext w
      simp only [Finset.sum_apply]
    rw [he]
    filter_upwards [condExp_finsetSum (fun t (_ : t ∈ S) => hgi t) F] with z hz
    simpa only [Finset.sum_apply] using hz
  have hall : ∀ᵐ z ∂μ, ∀ t ∈ S, condExp F μ (g t) z ≤ Q :=
    (Filter.eventually_all_finite S.finite_toSet).mpr hg
  filter_upwards [hle, hlin, hall] with z hz hl hh
  apply hz.trans
  rw [hl]
  calc
    _ ≤ ∑ _t ∈ S, Q := Finset.sum_le_sum fun t ht => hh t ht
    _ = (S.card : ℝ)*Q := by simp
    _ ≤ 2*Q := mul_le_mul_of_nonneg_right (by
      have hc : S.card ≤ 2 := by
        by_cases hab : a = b
        · simp [S, hab]
        · simp [S, hab]
      exact_mod_cast hc) hQ

end SFLean.Full.Routes.Fix.Reuse.RTW053
