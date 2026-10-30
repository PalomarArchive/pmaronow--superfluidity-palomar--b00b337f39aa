module

public import SFLean.W.SDX025.KernelL2

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate BigOperators

namespace SFLean.Full.W.SDX025

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ]

def columnCoefficient (μ : Measure Y) (k : Y → Y → ℂ) (g : Lp ℂ 2 μ)
    (y : Y) : ℂ := ∫ x, conj (g x) * k x y ∂μ

theorem columnCoefficient_measurable {k : Y → Y → ℂ}
    (hk : MemLp (fun xy : Y × Y => k xy.1 xy.2) 2 (μ.prod μ))
    (g : Lp ℂ 2 μ) : AEStronglyMeasurable (columnCoefficient μ k g) μ := by
  exact (((Lp.aestronglyMeasurable g).star.comp_fst.mul
    hk.aestronglyMeasurable).prod_swap).integral_prod_right'

theorem columnCoefficient_eq_inner {k : Y → Y → ℂ}
    (hk : MemLp (fun xy : Y × Y => k xy.1 xy.2) 2 (μ.prod μ))
    (g : Lp ℂ 2 μ) :
    ∀ᵐ y ∂μ, columnCoefficient μ k g y =
      inner ℂ g (kernelSection μ (fun x y => k y x) y) := by
  filter_upwards [kernel_slices_memLp (k := fun x y => k y x)
    (kernel_swap_memLp hk)] with y hy
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [kernelSection_coe (k := fun x y => k y x) hy] with x hx
  simp [hx, RCLike.inner_apply, mul_comm]

theorem kernel_column_pairing {k : Y → Y → ℂ}
    (hk : MemLp (fun xy : Y × Y => k xy.1 xy.2) 2 (μ.prod μ))
    (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hA : ∀ f, ∀ᵐ x ∂μ, Integrable (fun y => k x y * f y) μ ∧
      A f x = ∫ y, k x y * f y ∂μ)
    (f g : Lp ℂ 2 μ) :
    Integrable (fun y => columnCoefficient μ k g y * f y) μ ∧
      inner ℂ g (A f) = ∫ y, columnCoefficient μ k g y * f y ∂μ := by
  have hi := kernel_triple_integrable hk f g
  have he (y : Y) : (∫ x, conj (g x) * k x y * f y ∂μ) =
      columnCoefficient μ k g y * f y := integral_mul_const _ _
  refine ⟨?_, ?_⟩
  · exact hi.integral_prod_right.congr (ae_of_all _ he)
  · calc
      inner ℂ g (A f) = ∫ x, conj (g x) * (A f) x ∂μ := by
        simp only [L2.inner_def, RCLike.inner_apply, mul_comm]
      _ = ∫ x, ∫ y, conj (g x) * k x y * f y ∂μ ∂μ := by
        apply integral_congr_ae
        filter_upwards [hA f] with x hx
        rw [hx.2, ← integral_const_mul]
        congr 1
        ext y
        exact (mul_assoc _ _ _).symm
      _ = ∫ y, ∫ x, conj (g x) * k x y * f y ∂μ ∂μ :=
        integral_integral_swap hi
      _ = ∫ y, columnCoefficient μ k g y * f y ∂μ := by simp_rw [he]

omit [SFinite μ] in
theorem kernel_row_inner {k : Y → Y → ℂ} {x : Y} (hx : MemLp (k x) 2 μ)
    (f : Lp ℂ 2 μ) :
    inner ℂ (kernelSection μ (fun x y => conj (k x y)) x) f =
      ∫ y, k x y * f y ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [kernelSection_coe (k := fun x y => conj (k x y)) hx.star] with y hy
  simp [hy, RCLike.inner_apply, mul_comm]

theorem basis_sum_bound {H I : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (a : HilbertBasis I ℂ H) (u v : H) (s : Finset I) :
    ‖∑ i ∈ s, inner ℂ u (a i) * inner ℂ (a i) v‖ ≤
      (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by
  have hu := a.orthonormal.sum_inner_products_le (s := s) u
  have hv := a.orthonormal.sum_inner_products_le (s := s) v
  calc
    ‖∑ i ∈ s, inner ℂ u (a i) * inner ℂ (a i) v‖ ≤
        ∑ i ∈ s, ‖inner ℂ u (a i) * inner ℂ (a i) v‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, (‖inner ℂ (a i) u‖ ^ 2 + ‖inner ℂ (a i) v‖ ^ 2) / 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, norm_inner_symm]
      nlinarith [sq_nonneg (‖inner ℂ (a i) u‖ - ‖inner ℂ (a i) v‖)]
    _ ≤ (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      linarith

end SFLean.Full.W.SDX025
