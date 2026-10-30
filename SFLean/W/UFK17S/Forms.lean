module

public import SFLean.W.HFKA06.KernelIntegrability

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK17S

open Contrib.BHYP

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

theorem integral_norm_le_L2 (f : Lp ℂ 2 μ) :
    ∫ x, ‖f x‖ ∂μ ≤ ‖f‖ * (μ univ ^ (1 / 2 : ℝ)).toReal := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (μ := μ) (f := ⇑f) (show (1 : ℝ≥0∞) ≤ 2 by norm_num)
      (Lp.stronglyMeasurable f).aestronglyMeasurable
  norm_num only [ENNReal.toReal_one, ENNReal.toReal_ofNat, div_one] at h
  have hfin : eLpNorm (⇑f) 2 μ * μ univ ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top (Lp.memLp f).eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ univ))
  have hr := ENNReal.toReal_mono hfin h
  rw [eLpNorm_one_eq_lintegral_enorm
    (Lp.stronglyMeasurable f).aestronglyMeasurable, ← integral_norm_eq_lintegral_enorm
      (Lp.stronglyMeasurable f).aestronglyMeasurable, ENNReal.toReal_mul,
    ← Lp.norm_def] at hr
  convert hr using 1 <;> norm_num

theorem kernelPair_norm_bound (K : X → X → ℂ) (C : ℝ)
    (hbound : ∀ x y, ‖K x y‖ ≤ C) (f g : Lp ℂ 2 μ) (z : X × X) :
    ‖kernelPair μ K f g z‖ ≤ C * (‖g z.1‖ * ‖f z.2‖) := by
  rw [kernelPair, norm_mul, norm_mul, norm_star]
  calc
    _ ≤ ‖g z.1‖ * C * ‖f z.2‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hbound z.1 z.2) (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

theorem kernelPair_integrable (K : X → X → ℂ)
    (hK : Measurable (fun z : X × X => K z.1 z.2))
    (C : ℝ) (hbound : ∀ x y, ‖K x y‖ ≤ C) (f g : Lp ℂ 2 μ) :
    Integrable (kernelPair μ K f g) (μ.prod μ) := by
  have hi : Integrable (fun z : X × X => C * (‖g z.1‖ * ‖f z.2‖)) (μ.prod μ) :=
    (((Lp.memLp g).integrable (by norm_num)).norm.mul_prod
      ((Lp.memLp f).integrable (by norm_num)).norm).const_mul C
  refine hi.mono' ?_ (Filter.Eventually.of_forall
    (kernelPair_norm_bound μ K C hbound f g))
  exact ((Complex.continuous_conj.measurable.comp
    ((Lp.stronglyMeasurable g).measurable.comp measurable_fst)).mul hK).mul
      ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)
    |>.aestronglyMeasurable

def integralPair (K : X → X → ℂ) (f g : Lp ℂ 2 μ) : ℂ :=
  ∫ z, kernelPair μ K f g z ∂μ.prod μ

theorem integralPair_norm_le (K : X → X → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x y, ‖K x y‖ ≤ C) (f g : Lp ℂ 2 μ) :
    ‖integralPair μ K f g‖ ≤
      (C * (μ univ ^ (1 / 2 : ℝ)).toReal ^ 2) * ‖f‖ * ‖g‖ := by
  have hf := (Lp.memLp f).integrable (by norm_num)
  have hg := (Lp.memLp g).integrable (by norm_num)
  calc
    _ ≤ ∫ z : X × X, C * (‖g z.1‖ * ‖f z.2‖) ∂μ.prod μ :=
      norm_integral_le_of_norm_le ((hg.norm.mul_prod hf.norm).const_mul C)
        (Filter.Eventually.of_forall (kernelPair_norm_bound μ K C hbound f g))
    _ = C * ((∫ x, ‖g x‖ ∂μ) * ∫ y, ‖f y‖ ∂μ) := by
      rw [integral_const_mul, integral_prod_mul (fun x => ‖g x‖) (fun x => ‖f x‖)]
    _ ≤ C * ((‖g‖ * (μ univ ^ (1 / 2 : ℝ)).toReal) *
        (‖f‖ * (μ univ ^ (1 / 2 : ℝ)).toReal)) := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact mul_le_mul (integral_norm_le_L2 μ g) (integral_norm_le_L2 μ f)
        (integral_nonneg fun _ => norm_nonneg _)
        (mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg)
    _ = _ := by ring

theorem integralPair_add_left (K : X → X → ℂ)
    (hi : ∀ f g, Integrable (kernelPair μ K f g) (μ.prod μ))
    (f₁ f₂ g : Lp ℂ 2 μ) :
    integralPair μ K (f₁ + f₂) g = integralPair μ K f₁ g + integralPair μ K f₂ g := by
  unfold integralPair
  rw [← integral_add (hi f₁ g) (hi f₂ g)]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_add f₁ f₂)] with z hz
  change (f₁ + f₂) z.2 = f₁ z.2 + f₂ z.2 at hz
  simp only [kernelPair, hz, Pi.add_apply, mul_add]

theorem integralPair_smul_left (K : X → X → ℂ) (c : ℂ) (f g : Lp ℂ 2 μ) :
    integralPair μ K (c • f) g = c * integralPair μ K f g := by
  unfold integralPair
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_smul c f)] with z hz
  change (c • f) z.2 = c * f z.2 at hz
  simp only [kernelPair, hz, Pi.smul_apply, smul_eq_mul]
  ring

theorem integralPair_add_right (K : X → X → ℂ)
    (hi : ∀ f g, Integrable (kernelPair μ K f g) (μ.prod μ))
    (f g₁ g₂ : Lp ℂ 2 μ) :
    integralPair μ K f (g₁ + g₂) = integralPair μ K f g₁ + integralPair μ K f g₂ := by
  unfold integralPair
  rw [← integral_add (hi f g₁) (hi f g₂)]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp (Lp.coeFn_add g₁ g₂)] with z hz
  change (g₁ + g₂) z.1 = g₁ z.1 + g₂ z.1 at hz
  simp only [kernelPair, hz, Pi.add_apply, star_add, add_mul]

theorem integralPair_smul_right (K : X → X → ℂ) (c : ℂ) (f g : Lp ℂ 2 μ) :
    integralPair μ K f (c • g) = star c * integralPair μ K f g := by
  unfold integralPair
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp (Lp.coeFn_smul c g)] with z hz
  change (c • g) z.1 = c * g z.1 at hz
  simp only [kernelPair, hz, Pi.smul_apply, smul_eq_mul, star_mul]
  ring

theorem bounded_kernel_form (S : Submodule ℂ (Lp ℂ 2 μ)) (K : X → X → ℂ)
    (hK : Measurable (fun z : X × X => K z.1 z.2))
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ x y, ‖K x y‖ ≤ C) :
    ∃ B : S →L⋆[ℂ] S →L[ℂ] ℂ,
      ∀ f g : S, B f g = star (integralPair μ K f g) := by
  let hi := kernelPair_integrable μ K hK C hbound
  let a : S → S → ℂ := fun f g => star (integralPair μ K f g)
  have hadd₁ : ∀ f₁ f₂ g, a (f₁ + f₂) g = a f₁ g + a f₂ g := by
    intro f₁ f₂ g
    exact (congrArg star (integralPair_add_left μ K hi f₁ f₂ g)).trans (star_add _ _)
  have hsmul₁ : ∀ (c : ℂ) f g, a (c • f) g = star c • a f g := by
    intro c f g
    change star (integralPair μ K (c • (f : Lp ℂ 2 μ)) g) = _
    rw [integralPair_smul_left, star_mul, smul_eq_mul]
    dsimp [a]
    ring
  have hadd₂ : ∀ f g₁ g₂, a f (g₁ + g₂) = a f g₁ + a f g₂ := by
    intro f g₁ g₂
    exact (congrArg star (integralPair_add_right μ K hi f g₁ g₂)).trans (star_add _ _)
  have hsmul₂ : ∀ (c : ℂ) f g, a f (c • g) = c • a f g := by
    intro c f g
    change star (integralPair μ K f (c • (g : Lp ℂ 2 μ))) = _
    rw [integralPair_smul_right, star_mul, star_star, smul_eq_mul]
    dsimp [a]
    ring
  let b : S →ₗ⋆[ℂ] S →ₗ[ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) a hadd₁ hsmul₁ hadd₂ hsmul₂
  have hb : ∀ f g : S, ‖b f g‖ ≤
      (C * (μ univ ^ (1 / 2 : ℝ)).toReal ^ 2) * ‖f‖ * ‖g‖ := by
    intro f g
    change ‖star (integralPair μ K f g)‖ ≤ _
    rw [norm_star]
    exact integralPair_norm_le μ K C hC hbound f g
  exact ⟨b.mkContinuous₂ _ hb, fun _ _ => rfl⟩

end SFLean.Full.W.UFK17S
