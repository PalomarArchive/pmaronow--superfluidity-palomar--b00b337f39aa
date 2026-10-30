module

public import SFLean.W.UFK22S.KernelActions

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK22S

open Contrib.BHYP

variable {X ι : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (D : Set (Operators.FormJet (Lp ℂ 2 μ) ι))

theorem bounded_kernel_sandwich (K₀ K : X → X → ℂ)
    (hK₀ : Measurable (Function.uncurry K₀)) (hK : Measurable (Function.uncurry K))
    (C₀ C : ℝ) (hC₀ : 0 ≤ C₀) (hC : 0 ≤ C)
    (hb₀ : ∀ x y, ‖K₀ x y‖ ≤ C₀) (hb : ∀ x y, ‖K x y‖ ≤ C)
    (V : X → ℝ) (hV : Measurable V) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ x, |V x| ≤ M) (f g : Lp ℂ 2 μ) :
    (∫ z, kernelPair μ (fun x y => ∫ w, K₀ x w * (V w : ℂ) * K w y ∂μ) f g z
      ∂(μ.prod μ)) =
      ∫ w, (∫ x, star (g x) * K₀ x w ∂μ) * (V w : ℂ) *
        (∫ y, K w y * f y ∂μ) ∂μ := by
  let F : (X × X) → X → ℂ := fun z w =>
    star (g z.1) * K₀ z.1 w * (V w : ℂ) * K w z.2 * f z.2
  have hF : Measurable (Function.uncurry F) := by
    exact ((((Complex.continuous_conj.measurable.comp
      ((Lp.stronglyMeasurable g).measurable.comp (measurable_fst.comp measurable_fst))).mul
        (hK₀.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).mul
          (Complex.measurable_ofReal.comp (hV.comp measurable_snd))).mul
            (hK.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).mul
              ((Lp.stronglyMeasurable f).measurable.comp (measurable_snd.comp measurable_fst))
  have hmajor : Integrable (fun p : (X × X) × X =>
      (C₀ * M * C) * (‖g p.1.1‖ * ‖f p.1.2‖) * (1 : ℝ)) ((μ.prod μ).prod μ) :=
    ((((Lp.memLp g).integrable (by norm_num)).norm.mul_prod
      ((Lp.memLp f).integrable (by norm_num)).norm).const_mul _).mul_prod (integrable_const 1)
  have hi : Integrable (Function.uncurry F) ((μ.prod μ).prod μ) := by
    apply hmajor.mono' hF.aestronglyMeasurable
    exact Eventually.of_forall fun p => by
      simp only [F, Function.uncurry, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
      calc
        _ ≤ ‖g p.1.1‖ * C₀ * M * C * ‖f p.1.2‖ := by
          gcongr
          · exact hb₀ _ _
          · exact hbound _
          · exact hb _ _
        _ = _ := by ring
  have hfactor (w : X) : (∫ z, F z w ∂(μ.prod μ)) =
      (∫ x, star (g x) * K₀ x w ∂μ) * (V w : ℂ) * (∫ y, K w y * f y ∂μ) := by
    calc
      _ = ∫ z : X × X, (star (g z.1) * K₀ z.1 w) *
          ((V w : ℂ) * (K w z.2 * f z.2)) ∂(μ.prod μ) := by
        congr 1
        funext z
        dsimp only [F]
        ring
      _ = (∫ x, star (g x) * K₀ x w ∂μ) *
          ∫ y, (V w : ℂ) * (K w y * f y) ∂μ :=
        integral_prod_mul (μ := μ) (ν := μ) (fun x => star (g x) * K₀ x w)
          (fun y => (V w : ℂ) * (K w y * f y))
      _ = _ := by rw [integral_const_mul]; ring
  calc
    _ = ∫ z : X × X, ∫ w, F z w ∂μ ∂(μ.prod μ) := by
      congr 1
      funext z
      simp only [kernelPair, F, ← integral_const_mul, ← integral_mul_const]
      congr 1
      funext w
      ring
    _ = ∫ w, ∫ z, F z w ∂(μ.prod μ) ∂μ := integral_integral_swap hi
    _ = _ := by simp_rw [hfactor]

theorem kernel_sandwich_pairing (K₀ K : X → X → ℂ)
    (hK₀ : Measurable (Function.uncurry K₀)) (hK : Measurable (Function.uncurry K))
    (C₀ C : ℝ) (hC₀ : 0 ≤ C₀) (hC : 0 ≤ C)
    (hb₀ : ∀ x y, ‖K₀ x y‖ ≤ C₀) (hb : ∀ x y, ‖K x y‖ ≤ C)
    (V : X → ℝ) (hV : Measurable V) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ x, |V x| ≤ M)
    (P₀ P : Operators.physicalSpace D →L[ℂ] Operators.physicalSpace D)
    (f g : Operators.physicalSpace D)
    (hrow : (P f : Lp ℂ 2 μ) =ᵐ[μ]
      fun w => ∫ y, K w y * (f : Lp ℂ 2 μ) y ∂μ)
    (hcol : (fun w => star ((P₀.adjoint g : Lp ℂ 2 μ) w)) =ᵐ[μ]
      fun w => ∫ x, star ((g : Lp ℂ 2 μ) x) * K₀ x w ∂μ) :
    (∫ z, kernelPair μ (fun x y => ∫ w, K₀ x w * (V w : ℂ) * K w y ∂μ)
      (f : Lp ℂ 2 μ) (g : Lp ℂ 2 μ) z ∂(μ.prod μ)) =
      inner ℂ g (P₀ (HFKA05.compressedPotential μ V hV M hbound D (P f))) := by
  rw [bounded_kernel_sandwich μ K₀ K hK₀ hK C₀ C hC₀ hC hb₀ hb V hV M hM hbound f g]
  calc
    _ = ∫ w, star ((P₀.adjoint g : Lp ℂ 2 μ) w) * (V w : ℂ) *
        (P f : Lp ℂ 2 μ) w ∂μ := by
      apply integral_congr_ae
      filter_upwards [hrow, hcol] with w hr hc
      rw [hr, hc]
    _ = inner ℂ (P₀.adjoint g)
        (HFKA05.compressedPotential μ V hV M hbound D (P f)) :=
      (compressedPotential_pairing μ D V hV M hbound (P f) (P₀.adjoint g)).symm
    _ = _ := ContinuousLinearMap.adjoint_inner_left _ _ _

end SFLean.Full.W.UFK22S
