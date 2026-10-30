module

public import SFLean.W.UFK07S.KernelAction
public import SFLean.W.UFK07S.Convolution

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK07S
open SFLean.Full.Contrib.BHYP

attribute [local irreducible] periodicMass periodicKernel

theorem positive_time_composition
    (hconv : Contrib.UFK07S.PeriodicZeroMassConvolutionStatement)
    (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length)
    (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L)) (hG : IsOpen G)
    (P : ℝ → Space ι L G →L[ℂ] Space ι L G)
    (hpair : Contrib.HFKA05.KernelPairingStatement (periodicLaw ι L)
      (periodicFormDomain ι L G) (periodicKernel ι L κ G (fun _ => 0)) P)
    (s t : Defs.Paths.Duration) : P (s.val+t.val) = (P s.val).comp (P t.val) := by
  let := HFKA06.periodicLaw_finite ι L
  apply ContinuousLinearMap.ext
  intro f
  obtain ⟨B, hB0, hB⟩ := HFKA06.periodicKernel_zero_uniform_bound ι L κ hκ s
  obtain ⟨C, hC0, hC⟩ := HFKA06.periodicKernel_zero_uniform_bound ι L κ hκ t
  have hmS := HFKA06.measurable_periodicKernel_zero ι L κ hκ G hG s
  have hmT := HFKA06.measurable_periodicKernel_zero ι L κ hκ G hG t
  have hf : Integrable (fun y => ‖(f : PeriodicL2 ι L) y‖) (periodicLaw ι L) :=
    ((Lp.memLp (f : PeriodicL2 ι L)).integrable (by norm_num)).norm
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [represented_kernel_action κ hκ G hG P hpair
      (s.val+t.val) (add_pos s.property t.property) f,
    represented_kernel_action κ hκ G hG P hpair s.val s.property (P t.val f)]
      with x hx hxs
  rw [ContinuousLinearMap.comp_apply, hx, hxs]
  have hprod : Integrable (fun z : Periodic ι L × Periodic ι L =>
      periodicKernel ι L κ G (fun _ => 0) s x z.1 *
        periodicKernel ι L κ G (fun _ => 0) t z.1 z.2 * (f : PeriodicL2 ι L) z.2)
      ((periodicLaw ι L).prod (periodicLaw ι L)) := by
    have hmajor : Integrable (fun z : Periodic ι L × Periodic ι L =>
        (B*C) * ‖(f : PeriodicL2 ι L) z.2‖) ((periodicLaw ι L).prod (periodicLaw ι L)) :=
      (hf.comp_snd (periodicLaw ι L)).const_mul _
    refine hmajor.mono' ?_ (ae_of_all _ fun z => ?_)
    · exact (((hmS.comp (measurable_const.prodMk measurable_fst)).mul hmT).mul
        ((Lp.stronglyMeasurable (f : PeriodicL2 ι L)).measurable.comp
          measurable_snd)).aestronglyMeasurable
    · rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hB G hG x z.1) (hC G hG z.1 z.2) (norm_nonneg _) hB0)
        (norm_nonneg _)
  dsimp only [kernelAction]
  calc
    _ = ∫ y, (∫ z, periodicKernel ι L κ G (fun _ => 0) s x z *
          periodicKernel ι L κ G (fun _ => 0) t z y ∂periodicLaw ι L) *
        (f : PeriodicL2 ι L) y ∂periodicLaw ι L := by
      simp_rw [kernel_convolution_of_mass hconv ι L κ hκ G hG s t]
    _ = ∫ y, ∫ z, periodicKernel ι L κ G (fun _ => 0) s x z *
          periodicKernel ι L κ G (fun _ => 0) t z y * (f : PeriodicL2 ι L) y
        ∂periodicLaw ι L ∂periodicLaw ι L := by simp_rw [integral_mul_const]
    _ = ∫ z, ∫ y, periodicKernel ι L κ G (fun _ => 0) s x z *
          periodicKernel ι L κ G (fun _ => 0) t z y * (f : PeriodicL2 ι L) y
        ∂periodicLaw ι L ∂periodicLaw ι L := (integral_integral_swap hprod).symm
    _ = ∫ z, periodicKernel ι L κ G (fun _ => 0) s x z *
        (∫ y, periodicKernel ι L κ G (fun _ => 0) t z y * (f : PeriodicL2 ι L) y
          ∂periodicLaw ι L) ∂periodicLaw ι L := by
      simp_rw [mul_assoc, integral_const_mul]
    _ = _ := integral_congr_ae
      ((represented_kernel_action κ hκ G hG P hpair t.val t.property f).mono
        fun z hz => by rw [hz]; rfl)

theorem PeriodicZeroCompositionStatement_of_mass_convolution
    (hconv : Contrib.UFK07S.PeriodicZeroMassConvolutionStatement) :
    SFLean.Full.Contrib.UFK.PeriodicZeroCompositionStatement := by
  intro ι _ _ L κ hκ G hG P hpair hzero s t hs ht
  rcases eq_or_lt_of_le hs with hs0 | hspos
  · subst s
    ext f
    simp [hzero 0 le_rfl]
  · rcases eq_or_lt_of_le ht with ht0 | htpos
    · subst t
      ext f
      simp [hzero 0 le_rfl]
    · exact positive_time_composition hconv ι L κ hκ G hG P hpair ⟨s, hspos⟩ ⟨t, htpos⟩

end SFLean.Full.W.UFK07S
