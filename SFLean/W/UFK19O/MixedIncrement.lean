module

public import SFLean.W.UFK19O.KernelBound
public import SFLean.W.UFK18S.KernelAction
public import SFLean.W.UFK19S.PeriodicFieldContinuity

@[expose] public section

/-! The mixed increment estimate on the literal periodic carrier, which closes the UFK19S
reduction of clamped strong continuity. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK19O
open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths SFLean.Full.Operators

section Generic

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

theorem pair_eq_row {k : X → X → ℂ} (hk : Measurable (fun z : X × X => k z.1 z.2))
    {C : ℝ} (hb : ∀ x y, ‖k x y‖ ≤ C) (f g : Lp ℂ 2 μ) :
    (∫ z, kernelPair μ k f g z ∂(μ.prod μ)) =
      ∫ x, star (g x) * UFK18S.kernelRow μ k f x ∂μ := by
  rw [integral_prod _ (UFK18S.kernelPair_integrable μ hk hb f g)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change (∫ y, star (g x) * k x y * f y ∂μ) = star (g x) * (∫ y, k x y * f y ∂μ)
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun y => mul_assoc _ _ _

/-- Convolution kernel of two bounded kernels. -/
def convKernel (k₁ k₂ : X → X → ℂ) (x y : X) : ℂ := ∫ z, k₁ x z * k₂ z y ∂μ

theorem measurable_convKernel {k₁ k₂ : X → X → ℂ}
    (h₁ : Measurable (fun z : X × X => k₁ z.1 z.2))
    (h₂ : Measurable (fun z : X × X => k₂ z.1 z.2)) :
    Measurable (fun z : X × X => convKernel μ k₁ k₂ z.1 z.2) := by
  have hm : Measurable (fun p : (X × X) × X => k₁ p.1.1 p.2 * k₂ p.2 p.1.2) :=
    (h₁.comp (measurable_fst.comp measurable_fst |>.prodMk measurable_snd)).mul
      (h₂.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem convKernel_bound {k₁ k₂ : X → X → ℂ} {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hb₁ : ∀ x y, ‖k₁ x y‖ ≤ C₁) (hb₂ : ∀ x y, ‖k₂ x y‖ ≤ C₂) (x y : X) :
    ‖convKernel μ k₁ k₂ x y‖ ≤ C₁ * C₂ * μ.real univ := by
  apply norm_integral_le_of_norm_le_const
  exact ae_of_all _ fun z => by
    rw [norm_mul]
    exact mul_le_mul (hb₁ x z) (hb₂ z y) (norm_nonneg _) hC₁

/-- The pairing of a composition of two bounded integral actions. -/
theorem pair_comp {k₁ k₂ : X → X → ℂ}
    (h₁ : Measurable (fun z : X × X => k₁ z.1 z.2))
    (h₂ : Measurable (fun z : X × X => k₂ z.1 z.2))
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hb₁ : ∀ x y, ‖k₁ x y‖ ≤ C₁)
    (hb₂ : ∀ x y, ‖k₂ x y‖ ≤ C₂) (f g h : Lp ℂ 2 μ)
    (hh : (h : X → ℂ) =ᵐ[μ] UFK18S.kernelRow μ k₂ f) :
    (∫ z, kernelPair μ k₁ h g z ∂(μ.prod μ)) =
      ∫ z, kernelPair μ (convKernel μ k₁ k₂) f g z ∂(μ.prod μ) := by
  rw [pair_eq_row μ h₁ hb₁, pair_eq_row μ (measurable_convKernel μ h₁ h₂)
    (convKernel_bound μ hC₁ hb₁ hb₂)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    dsimp only
    congr 1
    change (∫ y, k₁ x y * h y ∂μ) = ∫ z, (∫ y, k₁ x y * k₂ y z ∂μ) * f z ∂μ
    rw [← UFK18S.kernelRow_convolution μ h₁ h₂ hb₁ hb₂ f x]
    apply integral_congr_ae
    filter_upwards [hh] with y hy
    rw [hy]

end Generic

attribute [local irreducible] periodicMass periodicKernel

theorem PeriodicMixedIncrementStatement_holds :
    Contrib.UFK19S.PeriodicMixedIncrementStatement := by
  intro ι _ _ L κ hκ G hG hzero V hV M hM hbound Q hQ s t hs ht f g hi₁ _
  let := HFKA06.periodicLaw_finite ι L
  let μ := periodicLaw ι L
  obtain ⟨Q₀, hQ₀, -, -, -, -, hb₀, -⟩ := hzero
  have hbQ₀ : ∀ t, 0 ≤ t → ∀ f, ‖Q₀ t f‖ ≤ ‖f‖ := by
    intro t ht f
    simpa using hb₀ t ht f
  let s' : Duration := ⟨s, hs⟩
  let t' : Duration := ⟨t, ht⟩
  let k₁ := periodicKernel ι L κ G V s'
  let k₂ := periodicKernel ι L κ G (fun _ => 0) t'
  have h₁ : Measurable (fun z : Periodic ι L × Periodic ι L => k₁ z.1 z.2) :=
    UFK18S.measurable_periodicKernel ι L κ hκ G hG V hV M hM hbound s'
  have h₂ : Measurable (fun z : Periodic ι L × Periodic ι L => k₂ z.1 z.2) :=
    HFKA06.measurable_periodicKernel_zero ι L κ hκ G hG t'
  obtain ⟨C₁, hC₁, hb₁⟩ := UFK18S.periodicKernel_uniform_bound ι L κ hκ G hG V hV M hM hbound s'
  obtain ⟨C₂, -, hb₂'⟩ := HFKA06.periodicKernel_zero_uniform_bound ι L κ hκ t'
  have hb₂ : ∀ x y, ‖k₂ x y‖ ≤ C₂ := hb₂' G hG
  have hrow : ((Q t f : PeriodicL2 ι L) : Periodic ι L → ℂ) =ᵐ[μ]
      UFK18S.kernelRow μ k₂ (f : PeriodicL2 ι L) :=
    UFK07S.represented_kernel_action κ hκ G hG Q hQ t ht f
  have hcomp := pair_comp μ h₁ h₂ hC₁ hb₁ hb₂ (f : PeriodicL2 ι L) (g : PeriodicL2 ι L)
    (Q t f : PeriodicL2 ι L) hrow
  have hmixint : Integrable (kernelPair μ (convKernel μ k₁ k₂) (f : PeriodicL2 ι L)
      (g : PeriodicL2 ι L)) (μ.prod μ) :=
    UFK18S.kernelPair_integrable μ (measurable_convKernel μ h₁ h₂)
      (convKernel_bound μ hC₁ hb₁ hb₂) _ _
  have hA := UFK19S.zero_absolute_pairing ι L κ hκ G hG Q₀ hQ₀ hbQ₀ (s+t) (add_pos hs ht) f g
  set c := Real.exp (M*s) * (Real.exp (M*t) - 1) with hc_def
  have hc : 0 ≤ c := mul_nonneg (Real.exp_nonneg _)
    (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hM ht.le)))
  change ‖(∫ z, kernelPair μ (periodicKernel ι L κ G V ⟨s+t, add_pos hs ht⟩)
      (f : PeriodicL2 ι L) (g : PeriodicL2 ι L) z ∂(μ.prod μ)) -
    ∫ z, kernelPair μ k₁ (Q t f : PeriodicL2 ι L) (g : PeriodicL2 ι L) z ∂(μ.prod μ)‖ ≤ c * ‖f‖ * ‖g‖
  rw [hcomp, ← integral_sub hi₁ hmixint]
  calc
    _ ≤ ∫ z, ‖kernelPair μ (periodicKernel ι L κ G V ⟨s+t, add_pos hs ht⟩)
          (f : PeriodicL2 ι L) (g : PeriodicL2 ι L) z -
        kernelPair μ (convKernel μ k₁ k₂) (f : PeriodicL2 ι L) (g : PeriodicL2 ι L) z‖
          ∂(μ.prod μ) := norm_integral_le_integral_norm _
    _ ≤ ∫ z : Periodic ι L × Periodic ι L,
        c * (‖(g : PeriodicL2 ι L) z.1‖ *
          ‖periodicKernel ι L κ G (fun _ => 0) ⟨s+t, add_pos hs ht⟩ z.1 z.2‖ *
            ‖(f : PeriodicL2 ι L) z.2‖) ∂(μ.prod μ) := by
      apply integral_mono (hi₁.sub hmixint).norm (hA.1.const_mul c)
      intro z
      have heq : kernelPair μ (periodicKernel ι L κ G V ⟨s+t, add_pos hs ht⟩)
            (f : PeriodicL2 ι L) (g : PeriodicL2 ι L) z -
          kernelPair μ (convKernel μ k₁ k₂) (f : PeriodicL2 ι L) (g : PeriodicL2 ι L) z =
          star ((g : PeriodicL2 ι L) z.1) *
            (periodicKernel ι L κ G V ⟨s+t, add_pos hs ht⟩ z.1 z.2 -
              convKernel μ k₁ k₂ z.1 z.2) * (f : PeriodicL2 ι L) z.2 := by
        simp only [kernelPair]
        ring
      have hk := mixed_kernel_bound κ hκ G hG V hV M hM hbound s' t' z.1 z.2
      dsimp only [Pi.sub_apply]
      rw [heq, norm_mul, norm_mul, norm_star]
      calc
        _ ≤ ‖(g : PeriodicL2 ι L) z.1‖ *
            (c * ‖periodicKernel ι L κ G (fun _ => 0) ⟨s+t, add_pos hs ht⟩ z.1 z.2‖) *
              ‖(f : PeriodicL2 ι L) z.2‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (norm_nonneg _))
            (norm_nonneg _)
        _ = _ := by ring
    _ ≤ c * (‖f‖ * ‖g‖) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hA.2 hc
    _ = c * ‖f‖ * ‖g‖ := by ring

end SFLean.Full.W.UFK19O
