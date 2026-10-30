module

public import SFLean.Full.Thermal.Sandwich.Colors
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped BigOperators ENNReal

namespace SFLean.Full.W.SDX005

open SFLean.Full.Thermal.Sandwich

variable {X : Type*} [MeasurableSpace X] {N C : ℕ}

theorem colored_power_formula (B : ColorGeometry X N C)
    (A : ColoredLabelled B →L[ℂ] ColoredLabelled B)
    (q : Configuration X N → ℂ)
    (hA : ∀ f σ, ∀ᵐ x ∂B.law.restrict (colorAllowed B σ),
      (A f σ) x = q x * (f σ) x) (n : ℕ) :
    ∀ f σ, ∀ᵐ x ∂B.law.restrict (colorAllowed B σ),
      ((A ^ n) f σ) x = q x ^ n * (f σ) x := by
  induction n with
  | zero =>
    intro f σ
    exact .of_forall fun x => by simp
  | succ n ih =>
    intro f σ
    filter_upwards [hA ((A ^ n) f) σ, ih f σ] with x ha hp
    rw [pow_succ']
    change (A ((A ^ n) f) σ) x = _
    rw [ha, hp, pow_succ']
    ring

theorem colored_exponential_formula (B : ColorGeometry X N C)
    (A : ColoredLabelled B →L[ℂ] ColoredLabelled B)
    (q : Configuration X N → ℂ)
    (hA : ∀ f σ, ∀ᵐ x ∂B.law.restrict (colorAllowed B σ),
      (A f σ) x = q x * (f σ) x) (f : ColoredLabelled B) (σ : Assignment N C) :
    ∀ᵐ x ∂B.law.restrict (colorAllowed B σ),
      (NormedSpace.exp A f σ) x = Complex.exp (q x) * (f σ) x := by
  let E : (ColoredLabelled B →L[ℂ] ColoredLabelled B) →L[ℂ]
      Lp ℂ 2 (B.law.restrict (colorAllowed B σ)) :=
    (PiLp.proj 2 _ σ).comp (ContinuousLinearMap.apply ℂ (ColoredLabelled B) f)
  let v : ℕ → Lp ℂ 2 (B.law.restrict (colorAllowed B σ)) :=
    fun n => E ((n.factorial⁻¹ : ℂ) • A ^ n)
  have hs : HasSum v (E (NormedSpace.exp A)) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).map E E.continuous
  have hn : Summable (fun n => ‖v n‖) := by
    apply Summable.of_nonneg_of_le (fun n => norm_nonneg (v n))
      (fun n => E.le_opNorm ((n.factorial⁻¹ : ℂ) • A ^ n))
    exact (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) A).mul_left ‖E‖
  have hv (n : ℕ) : ∀ᵐ x ∂B.law.restrict (colorAllowed B σ),
      v n x = (n.factorial⁻¹ : ℂ) * q x ^ n * (f σ) x := by
    filter_upwards [Lp.coeFn_smul (n.factorial⁻¹ : ℂ) ((A ^ n) f σ),
      colored_power_formula B A q hA n f σ] with x hs hp
    change ((n.factorial⁻¹ : ℂ) • ((A ^ n) f σ)) x = _
    rw [hs]
    simp only [Pi.smul_apply, smul_eq_mul, hp]
    ring
  filter_upwards [Lp.hasSum_coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr hn),
    ae_all_iff.mpr hv] with x hx hvx
  rw [hs.tsum_eq] at hx
  change HasSum (fun n => v n x) ((NormedSpace.exp A f σ) x) at hx
  have he := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (q x)).mul_right ((f σ) x)
  have hh : HasSum (fun n => v n x) (Complex.exp (q x) * (f σ) x) := by
    simpa only [hvx, smul_eq_mul, ← Complex.exp_eq_exp_ℂ] using he
  exact hx.unique hh

theorem ExponentialColorMultiplierStatement_holds (B : ColorGeometry X N C) :
    SFLean.Full.Thermal.Sandwich.ExponentialColorMultiplierStatement B := by
  intro _ A hA t f σ
  have ht : ∀ g τ, ∀ᵐ x ∂B.law.restrict (colorAllowed B τ),
      (((t : ℂ) • A) g τ) x = ((t : ℂ) * (totalColorLog B x : ℂ)) * (g τ) x := by
    intro g τ
    filter_upwards [Lp.coeFn_smul (t : ℂ) (A g τ), hA g τ] with x hs ha
    change ((t : ℂ) • (A g τ)) x = _
    rw [hs]
    simp only [Pi.smul_apply, smul_eq_mul, ha]
    ring
  filter_upwards [colored_exponential_formula B ((t : ℂ) • A)
    (fun x => (t : ℂ) * (totalColorLog B x : ℂ)) ht f σ] with x hx
  simpa only [multiplier, ← Complex.ofReal_mul, Complex.ofReal_exp] using hx

end SFLean.Full.W.SDX005
