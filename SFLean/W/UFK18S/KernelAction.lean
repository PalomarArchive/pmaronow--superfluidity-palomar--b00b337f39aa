module

public import SFLean.Full.Contrib.HFKA05.Nodes
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK18S

open Contrib.BHYP

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

def kernelRow (k : X → X → ℂ) (f : Lp ℂ 2 μ) (x : X) : ℂ :=
  ∫ y, k x y * f y ∂μ

variable {k : X → X → ℂ} (hk : Measurable (fun z : X × X => k z.1 z.2))
    {C : ℝ} (hb : ∀ x y, ‖k x y‖ ≤ C)

include hk hb in
theorem kernelRow_integrable (f : Lp ℂ 2 μ) (x : X) :
    Integrable (fun y => k x y * f y) μ :=
  ((Lp.memLp f).integrable (by norm_num)).bdd_mul
    (hk.of_uncurry_left.aestronglyMeasurable) (ae_of_all _ (hb x))

include hk in
theorem measurable_kernelRow (f : Lp ℂ 2 μ) : Measurable (kernelRow μ k f) := by
  have h := hk.mul ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

include hk hb in
theorem kernelRow_norm_le (f : Lp ℂ 2 μ) (x : X) :
    ‖kernelRow μ k f x‖ ≤ C * ∫ y, ‖f y‖ ∂μ := by
  have hf := ((Lp.memLp f).integrable (by norm_num)).norm
  calc
    _ ≤ ∫ y, ‖k x y * f y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, C * ‖f y‖ ∂μ := by
      apply integral_mono_ae (kernelRow_integrable μ hk hb f x).norm (hf.const_mul C)
      exact ae_of_all _ fun y => by
        change ‖k x y * f y‖ ≤ C * ‖f y‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hb x y) (norm_nonneg _)
    _ = _ := integral_const_mul _ _

include hk hb in
theorem kernelRow_memLp (f : Lp ℂ 2 μ) : MemLp (kernelRow μ k f) 2 μ :=
  MemLp.of_bound (measurable_kernelRow μ hk f).aestronglyMeasurable
    (C * ∫ y, ‖f y‖ ∂μ) (ae_of_all _ (kernelRow_norm_le μ hk hb f))

include hk hb in
theorem kernelPair_integrable (f g : Lp ℂ 2 μ) :
    Integrable (kernelPair μ k f g) (μ.prod μ) := by
  have hg : Integrable (fun x => star (g x)) μ :=
    ((Lp.memLp g).integrable (by norm_num)).norm.mono'
      ((Lp.aestronglyMeasurable g).star) (ae_of_all _ fun x => by simp)
  have hi := (hg.mul_prod
    ((Lp.memLp f).integrable (by norm_num))).bdd_mul hk.aestronglyMeasurable
      (ae_of_all _ fun z => hb z.1 z.2)
  convert hi using 1
  ext z
  simp only [kernelPair]
  ring

include hk hb in
theorem kernelRow_pairing (f g : Lp ℂ 2 μ) :
    inner ℂ g ((kernelRow_memLp μ hk hb f).toLp (kernelRow μ k f)) =
      ∫ z, kernelPair μ k f g z ∂(μ.prod μ) := by
  rw [L2.inner_def]
  calc
    _ = ∫ x, star (g x) * kernelRow μ k f x ∂μ := by
      apply integral_congr_ae
      filter_upwards [(kernelRow_memLp μ hk hb f).coeFn_toLp] with x hx
      simp only [RCLike.inner_apply, hx, starRingEnd_apply, mul_comm]
    _ = ∫ x, ∫ y, kernelPair μ k f g (x,y) ∂μ ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change star (g x) * (∫ y, k x y * f y ∂μ) = _
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun y => (mul_assoc _ _ _).symm
    _ = _ := (integral_prod _ (kernelPair_integrable μ hk hb f g)).symm

include hk hb in
theorem represented_kernelRow {ι : Type} [Fintype ι]
    (D : Set (Operators.FormJet (Lp ℂ 2 μ) ι))
    (A : Operators.physicalSpace D →L[ℂ] Operators.physicalSpace D)
    (hA : ∀ f g : Operators.physicalSpace D,
      inner ℂ g (A f) = ∫ z, kernelPair μ k f g z ∂(μ.prod μ))
    (f : Operators.physicalSpace D)
    (hcarrier : (kernelRow_memLp μ hk hb f).toLp (kernelRow μ k f) ∈
      Operators.physicalSpace D) :
    (A f : Lp ℂ 2 μ) =ᵐ[μ] kernelRow μ k f := by
  let u : Operators.physicalSpace D :=
    ⟨(kernelRow_memLp μ hk hb f).toLp (kernelRow μ k f), hcarrier⟩
  have he : A f = u := by
    apply ext_inner_left ℂ
    intro g
    exact (hA f g).trans (kernelRow_pairing μ hk hb f g).symm
  rw [he]
  exact (kernelRow_memLp μ hk hb f).coeFn_toLp

theorem kernelRow_convolution {k₁ k₂ : X → X → ℂ}
    (h₁ : Measurable (fun z : X × X => k₁ z.1 z.2))
    (h₂ : Measurable (fun z : X × X => k₂ z.1 z.2))
    {C₁ C₂ : ℝ} (hb₁ : ∀ x y, ‖k₁ x y‖ ≤ C₁)
    (hb₂ : ∀ x y, ‖k₂ x y‖ ≤ C₂) (f : Lp ℂ 2 μ) (x : X) :
    (∫ y, k₁ x y * kernelRow μ k₂ f y ∂μ) =
      ∫ z, (∫ y, k₁ x y * k₂ y z ∂μ) * f z ∂μ := by
  have hf : Integrable (fun yz : X × X => f yz.2) (μ.prod μ) := by
    exact ((memLp_one_iff_integrable.mpr ((Lp.memLp f).integrable
      (by norm_num))).comp_snd μ).integrable le_rfl
  have hm : Measurable (fun yz : X × X => k₁ x yz.1 * k₂ yz.1 yz.2) :=
    (h₁.of_uncurry_left.comp measurable_fst).mul h₂
  have hi : Integrable (fun yz : X × X => k₁ x yz.1 * k₂ yz.1 yz.2 * f yz.2)
      (μ.prod μ) := hf.bdd_mul hm.aestronglyMeasurable (ae_of_all _ fun yz => by
        rw [norm_mul]
        exact mul_le_mul (hb₁ x yz.1) (hb₂ yz.1 yz.2) (norm_nonneg _)
          ((norm_nonneg (k₁ x yz.1)).trans (hb₁ x yz.1)))
  calc
    _ = ∫ y, ∫ z, k₁ x y * k₂ y z * f z ∂μ ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        change k₁ x y * (∫ z, k₂ y z * f z ∂μ) = _
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun z => (mul_assoc _ _ _).symm
    _ = ∫ z, ∫ y, k₁ x y * k₂ y z * f z ∂μ ∂μ := integral_integral_swap hi
    _ = _ := by simp_rw [integral_mul_const]

theorem kernel_product_slice_integrable {k₁ k₂ : X → X → ℂ}
    (h₁ : Measurable (fun z : X × X => k₁ z.1 z.2))
    (h₂ : Measurable (fun z : X × X => k₂ z.1 z.2))
    {C₁ C₂ : ℝ} (hb₁ : ∀ x y, ‖k₁ x y‖ ≤ C₁)
    (hb₂ : ∀ x y, ‖k₂ x y‖ ≤ C₂) (x z : X) :
    Integrable (fun y => k₁ x y * k₂ y z) μ := by
  have hi : Integrable (fun y => k₁ x y) μ :=
    (integrable_const C₁).mono' h₁.of_uncurry_left.aestronglyMeasurable
      (ae_of_all _ (hb₁ x))
  exact hi.mul_bdd h₂.of_uncurry_right.aestronglyMeasurable
    (ae_of_all _ fun y => hb₂ y z)

end SFLean.Full.W.UFK18S
