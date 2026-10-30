module

public import SFLean.Full.Thermal.Sandwich.Colors
public import Mathlib.MeasureTheory.Function.Holder

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped BigOperators ENNReal ComplexConjugate

namespace SFLean.Full.W.SDX005

open SFLean.Full.Thermal.Sandwich

variable {X : Type*} [MeasurableSpace X] {N C : ℕ}

theorem totalColorLog_measurable (B : ColorGeometry X N C) (hB : ColorBounds B) :
    Measurable (totalColorLog B) := by
  unfold totalColorLog colorLog colorWeight
  apply Finset.measurable_sum
  intro i _
  apply measurable_const.mul
  apply Measurable.log
  apply measurable_const.add
  apply Finset.measurable_sum
  intro n _
  exact measurable_const.mul (((hB.2.1 n).comp (measurable_pi_apply i)).pow_const 2)

theorem totalColorLog_bounded (B : ColorGeometry X N C) (hB : ColorBounds B) :
    ∃ K : ℝ, ∀ x, |totalColorLog B x| ≤ K := by
  classical
  choose R hR using hB.2.2.1
  let M : ℝ := 1 + ∑ n, B.weight n * R n ^ 2
  have hc (x : X) : colorWeight B x ≤ M := by
    dsimp [colorWeight, M]
    apply add_le_add_right
    apply Finset.sum_le_sum
    intro n _
    exact mul_le_mul_of_nonneg_left
      (sq_le_sq' (abs_le.mp (hR n x)).1 (abs_le.mp (hR n x)).2) (hB.1 n)
  have hl (x : X) : |colorLog B x| ≤ M := by
    obtain ⟨hp, hn, _⟩ := scalarColorNormalization B hB.1 x
    rw [abs_of_nonneg hn]
    have hlog := Real.log_le_self hp.le
    have hlog0 := Real.log_nonneg (show 1 ≤ colorWeight B x by
      dsimp [colorWeight]; exact le_add_of_nonneg_right
        (Finset.sum_nonneg fun n _ => mul_nonneg (hB.1 n) (sq_nonneg _)))
    dsimp [colorLog]
    have := hc x
    linarith
  refine ⟨∑ _ : Fin N, M, fun x => ?_⟩
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hl (x i))

def l2Multiplier {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (q : Y → ℂ) (hq : MemLp q ∞ μ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL μ ∞ 2 2 (hq.toLp q)

theorem l2Multiplier_formula {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (q : Y → ℂ) (hq : MemLp q ∞ μ) (f : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, l2Multiplier μ q hq f x = q x * f x := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (hq.toLp q) f,
    hq.coeFn_toLp] with x hx hq'
  simpa [l2Multiplier, hq'] using hx

def diagonalMultiplier (B : ColorGeometry X N C) (q : Configuration X N → ℂ)
    (hq : ∀ σ, MemLp q ∞ (B.law.restrict (colorAllowed B σ))) :
    ColoredLabelled B →L[ℂ] ColoredLabelled B where
  toFun f := WithLp.toLp 2 (fun σ =>
    l2Multiplier (B.law.restrict (colorAllowed B σ)) q (hq σ) (f σ))
  map_add' f g := by
    apply PiLp.ext
    intro σ
    exact map_add _ _ _
  map_smul' c f := by
    apply PiLp.ext
    intro σ
    simpa only [PiLp.smul_apply, WithLp.toLp_ofLp, WithLp.ofLp_toLp, RingHom.id_apply]
      using map_smul (l2Multiplier (B.law.restrict (colorAllowed B σ)) q (hq σ)) c (f σ)
  cont := (PiLp.continuous_toLp 2
    (fun σ : Assignment N C => Lp ℂ 2 (B.law.restrict (colorAllowed B σ)))).comp
    (continuous_pi fun σ =>
    (l2Multiplier (B.law.restrict (colorAllowed B σ)) q (hq σ)).continuous.comp
      (PiLp.continuous_apply 2 _ σ))

theorem colorMultiplier_symmetric (B : ColorGeometry X N C)
    (A : ColoredLabelled B →L[ℂ] ColoredLabelled B) (hA : ColorMultiplierFormula B A) :
    A.IsSymmetric := by
  intro f g
  simp only [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hA f σ, hA g σ] with x hf hg
  change inner ℂ ((A f σ) x) ((g σ) x) = inner ℂ ((f σ) x) ((A g σ) x)
  rw [hf, hg]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem ColorNormalizationOperatorStatement_holds (B : ColorGeometry X N C) :
    SFLean.Full.Thermal.Sandwich.ColorNormalizationOperatorStatement B := by
  intro hB
  obtain ⟨K, hK⟩ := totalColorLog_bounded B hB
  have hq (σ : Assignment N C) : MemLp (fun x => (totalColorLog B x : ℂ)) ∞
      (B.law.restrict (colorAllowed B σ)) := by
    apply memLp_top_of_bound
      ((Complex.measurable_ofReal.comp (totalColorLog_measurable B hB)).aestronglyMeasurable) K
    exact .of_forall (fun x => by
      simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using hK x)
  let A := diagonalMultiplier B (fun x => (totalColorLog B x : ℂ)) hq
  have hf : ColorMultiplierFormula B A := fun f σ =>
    l2Multiplier_formula _ (fun x => (totalColorLog B x : ℂ)) (hq σ) (f σ)
  exact ⟨A, colorMultiplier_symmetric B A hf, hf⟩

end SFLean.Full.W.SDX005
