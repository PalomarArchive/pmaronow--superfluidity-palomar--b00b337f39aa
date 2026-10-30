module

public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.Probability.Kernel.Composition.WithDensity
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import SFLean.Full.Contrib.CC01.Model.Concrete.RowData

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace SFLean.Full.Contrib.CC01.Model.Row

theorem kernel_le_of_compProd_le {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace.CountableOrCountablyGenerated A B]
    (μ : Measure A) [IsFiniteMeasure μ] (κ η : Kernel A B)
    [IsFiniteKernel κ] [IsFiniteKernel η]
    (h : μ.compProd κ ≤ μ.compProd η) : ∀ᵐ a ∂μ, κ a ≤ η a := by
  have hac : ∀ᵐ a ∂μ, κ a ≪ η a :=
    (Measure.absolutelyContinuous_of_le h).kernel_of_compProd
  have heq : ∀ᵐ a ∂μ, κ a = η.withDensity (κ.rnDeriv η) a := by
    filter_upwards [hac] with a ha using (Kernel.withDensity_rnDeriv_eq ha).symm
  have hr : ∀ᵐ p ∂μ.compProd η, κ.rnDeriv η p.1 p.2 ≤ 1 := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Kernel.measurable_rnDeriv κ η)
    intro s hs _
    calc
      (∫⁻ p in s, κ.rnDeriv η p.1 p.2 ∂μ.compProd η) = (μ.compProd κ) s := by
        rw [Measure.compProd_congr heq, Measure.compProd_withDensity,
          withDensity_apply _ hs]
        exact Kernel.measurable_rnDeriv κ η
      _ ≤ (μ.compProd η) s := h s
      _ = ∫⁻ p in s, (1 : ℝ≥0∞) ∂μ.compProd η := by simp
  have hrr := Measure.ae_ae_of_ae_compProd hr
  filter_upwards [heq,hrr] with a ha hrow
  rw [ha, Kernel.withDensity_apply η (Kernel.measurable_rnDeriv κ η)]
  calc
    (η a).withDensity (κ.rnDeriv η a) ≤ (η a).withDensity (fun _ => 1) :=
      withDensity_mono hrow
    _ = η a := withDensity_one

theorem scaleKernel_finite {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (κ : Kernel A B) [IsFiniteKernel κ] (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    IsFiniteKernel (Concrete.scaleKernel c κ) := by
  refine ⟨⟨c*κ.bound, ENNReal.mul_lt_top hc.lt_top (Kernel.bound_lt_top κ), ?_⟩⟩
  intro a
  change c * κ a univ ≤ c * κ.bound
  exact mul_le_mul' le_rfl (Kernel.measure_le_bound κ a univ)

theorem compProd_smul_right {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) [SFinite μ] (κ : Kernel A B) [IsFiniteKernel κ]
    (c : ℝ≥0∞) (hc : c ≠ ⊤) : μ.compProd (Concrete.scaleKernel c κ) = c • μ.compProd κ := by
  letI := scaleKernel_finite κ c hc
  ext s hs
  rw [Measure.compProd_apply hs, Measure.smul_apply, Measure.compProd_apply hs]
  change (∫⁻ a, c * κ a (Prod.mk a ⁻¹' s) ∂μ) = c * ∫⁻ a, κ a (Prod.mk a ⁻¹' s) ∂μ
  exact lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left hs)

theorem compProd_mono_of_ae_le {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) [SFinite μ] (κ η : Kernel A B)
    [IsSFiniteKernel κ] [IsSFiniteKernel η]
    (h : ∀ᵐ a ∂μ, κ a ≤ η a) : μ.compProd κ ≤ μ.compProd η := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.compProd_apply hs, Measure.compProd_apply hs]
  apply lintegral_mono_ae
  filter_upwards [h] with a ha
  exact ha (Prod.mk a ⁻¹' s)

end SFLean.Full.Contrib.CC01.Model.Row
