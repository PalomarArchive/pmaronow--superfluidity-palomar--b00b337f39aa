module

public import SFLean.Full.Contrib.UFK22S.KernelRange
public import SFLean.W.HFKA05.Forms
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK22S

open Contrib.BHYP Contrib.UFK22S

variable {X ι : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (D : Set (Operators.FormJet (Lp ℂ 2 μ) ι))

theorem bounded_kernelPair_integrable (K : X → X → ℂ)
    (hK : Measurable (Function.uncurry K)) (C : ℝ)
    (hb : ∀ x y, ‖K x y‖ ≤ C) (f g : Lp ℂ 2 μ) :
    Integrable (kernelPair μ K f g) (μ.prod μ) := by
  have hi := (((Lp.memLp g).integrable (by norm_num)).norm.mul_prod
    ((Lp.memLp f).integrable (by norm_num)).norm).const_mul C
  apply hi.mono'
  · exact ((Complex.continuous_conj.measurable.comp
      ((Lp.stronglyMeasurable g).measurable.comp measurable_fst)).mul hK).mul
      ((Lp.stronglyMeasurable f).measurable.comp measurable_snd) |>.aestronglyMeasurable
  · exact Eventually.of_forall fun z => by
      simp only [kernelPair, norm_mul, norm_star]
      calc
        _ ≤ ‖g z.1‖ * C * ‖f z.2‖ := by gcongr; exact hb _ _
        _ = _ := by ring

theorem kernelPair_eq_inner_of_action (K : X → X → ℂ)
    (f g u : Lp ℂ 2 μ)
    (hi : Integrable (kernelPair μ K f g) (μ.prod μ))
    (hu : u =ᵐ[μ] fun x => ∫ y, K x y * f y ∂μ) :
    (∫ z, kernelPair μ K f g z ∂(μ.prod μ)) = inner ℂ g u := by
  rw [L2.inner_def, integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hu] with x hx
  simp only [hx, kernelPair, RCLike.inner_apply', starRingEnd_apply,
    ← integral_const_mul, mul_assoc]

theorem kernel_action_of_range (K : X → X → ℂ)
    (P : Operators.physicalSpace D →L[ℂ] Operators.physicalSpace D)
    (hr : KernelRangeStatement μ D K)
    (hp : ∀ f g : Operators.physicalSpace D,
      Integrable (kernelPair μ K (f : Lp ℂ 2 μ) (g : Lp ℂ 2 μ)) (μ.prod μ) ∧
        inner ℂ g (P f) = ∫ z, kernelPair μ K (f : Lp ℂ 2 μ)
          (g : Lp ℂ 2 μ) z ∂(μ.prod μ))
    (f : Operators.physicalSpace D) :
    (P f : Lp ℂ 2 μ) =ᵐ[μ] fun x => ∫ y, K x y * (f : Lp ℂ 2 μ) y ∂μ := by
  obtain ⟨u, hu⟩ := hr f
  have he : P f = u := by
    apply ext_inner_left ℂ
    intro g
    exact (hp f g).2.trans (kernelPair_eq_inner_of_action μ K f g u (hp f g).1 hu)
  simpa only [he] using hu

theorem kernel_adjoint_action_of_range (K : X → X → ℂ)
    (hK : Measurable (Function.uncurry K)) (C : ℝ)
    (hb : ∀ x y, ‖K x y‖ ≤ C)
    (P : Operators.physicalSpace D →L[ℂ] Operators.physicalSpace D)
    (hr : KernelRangeStatement μ D (fun x y => star (K y x)))
    (hp : ∀ f g : Operators.physicalSpace D,
      inner ℂ g (P f) = ∫ z, kernelPair μ K (f : Lp ℂ 2 μ)
        (g : Lp ℂ 2 μ) z ∂(μ.prod μ))
    (f : Operators.physicalSpace D) :
    (fun y => star ((P.adjoint f : Lp ℂ 2 μ) y)) =ᵐ[μ]
      fun y => ∫ x, star ((f : Lp ℂ 2 μ) x) * K x y ∂μ := by
  let K' : X → X → ℂ := fun x y => star (K y x)
  have hK' : Measurable (Function.uncurry K') :=
    Complex.continuous_conj.measurable.comp (hK.comp measurable_swap)
  have hb' : ∀ x y, ‖K' x y‖ ≤ C := by simpa only [K', norm_star] using fun x y => hb y x
  obtain ⟨u, hu⟩ := hr f
  have he : P.adjoint f = u := by
    apply ext_inner_left ℂ
    intro g
    have hi := bounded_kernelPair_integrable μ K' hK' C hb' f g
    calc
      inner ℂ g (P.adjoint f) = star (inner ℂ f (P g)) := by
        rw [ContinuousLinearMap.adjoint_inner_right]
        exact (inner_conj_symm (P g) f).symm
      _ = star (∫ z, kernelPair μ K (g : Lp ℂ 2 μ) (f : Lp ℂ 2 μ) z
          ∂(μ.prod μ)) := congrArg star (hp g f)
      _ = ∫ z, kernelPair μ K' (f : Lp ℂ 2 μ) (g : Lp ℂ 2 μ) z ∂(μ.prod μ) := by
        change (starRingEnd ℂ) (∫ z, kernelPair μ K (g : Lp ℂ 2 μ)
          (f : Lp ℂ 2 μ) z ∂(μ.prod μ)) = _
        rw [← integral_conj, ← integral_prod_swap]
        apply integral_congr_ae
        exact Eventually.of_forall fun z => by
          simp only [kernelPair, K', Prod.swap,
            star_mul, star_star, starRingEnd_apply]
          ring
      _ = inner ℂ g u := kernelPair_eq_inner_of_action μ K' f g u hi hu
  filter_upwards [hu] with x hx
  rw [he, hx]
  change (starRingEnd ℂ) (∫ y, star (K y x) * (f : Lp ℂ 2 μ) y ∂μ) = _
  rw [← integral_conj]
  congr 1
  funext y
  simp only [star_mul, star_star, starRingEnd_apply]

theorem compressedPotential_pairing (V : X → ℝ) (hV : Measurable V)
    (M : ℝ) (hbound : ∀ x, |V x| ≤ M)
    (f g : Operators.physicalSpace D) :
    inner ℂ g (HFKA05.compressedPotential μ V hV M hbound D f) =
      ∫ x, star ((g : Lp ℂ 2 μ) x) * (V x : ℂ) * (f : Lp ℂ 2 μ) x ∂μ := by
  simp only [HFKA05.compressedPotential, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
  rw [THW020.boundedMultiplier_inner]
  congr 1
  funext x
  simp only [RCLike.inner_apply', starRingEnd_apply]
  change (V x : ℂ) * (star ((g : Lp ℂ 2 μ) x) * (f : Lp ℂ 2 μ) x) = _
  ring

end SFLean.Full.W.UFK22S
