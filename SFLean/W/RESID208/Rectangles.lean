module

public import SFLean.W.RESID10.RepresentativeKernel
public import SFLean.W.RESID04.StateTests
public import SFLean.W.RESID04.Separation

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.RESID208

variable {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
  {ν : Measure A} {μ : Measure Ω} [SigmaFinite ν] [SigmaFinite μ]

theorem representative_test_integrable {v : Ω → Lp ℂ 2 ν} {F : Ω → A → ℂ}
    (hv : MemLp v 2 μ) (hF : StronglyMeasurable (Function.uncurry F))
    (hr : ∀ᵐ z ∂μ, v z =ᵐ[ν] F z) (u w : Lp ℂ 2 ν) :
    Integrable (fun P : A × A => star (u P.1) *
      (∫ z, F z P.1 * star (F z P.2) ∂μ) * w P.2) (ν.prod ν) := by
  have hi := (RESID10.representative_pair_integrable hv hF hr u w).integral_prod_right
  apply hi.congr
  filter_upwards [] with P
  calc
    _ = ∫ z, (star (u P.1) * (F z P.1 * star (F z P.2))) * w P.2 ∂μ := by
      congr 1
      ext z
      ring
    _ = _ := by rw [integral_mul_const, integral_const_mul]

theorem representative_rectangle {v : Ω → Lp ℂ 2 ν} {F : Ω → A → ℂ}
    (hv : MemLp v 2 μ) (hF : StronglyMeasurable (Function.uncurry F))
    (hr : ∀ᵐ z ∂μ, v z =ᵐ[ν] F z)
    (s t : Set A) (hs : MeasurableSet s) (hνs : ν s ≠ ⊤)
    (ht : MeasurableSet t) (hνt : ν t ≠ ⊤) :
    IntegrableOn (fun P : A × A => ∫ z, F z P.1 * star (F z P.2) ∂μ)
      (s ×ˢ t) (ν.prod ν) ∧
    (∫ P in s ×ˢ t, (∫ z, F z P.1 * star (F z P.2) ∂μ) ∂ν.prod ν) =
      ∫ z, inner ℂ (indicatorConstLp 2 hs hνs (1 : ℂ)) (v z) *
        inner ℂ (v z) (indicatorConstLp 2 ht hνt (1 : ℂ)) ∂μ := by
  let u := indicatorConstLp 2 hs hνs (1 : ℂ)
  let w := indicatorConstLp 2 ht hνt (1 : ℂ)
  have he := RESID04.indicator_tests_ae ν ν s t hs ht hνs hνt
    (fun P : A × A => ∫ z, F z P.1 * star (F z P.2) ∂μ)
  have hi := (representative_test_integrable hv hF hr u w).congr he
  refine ⟨(integrable_indicator_iff (hs.prod ht)).mp hi, ?_⟩
  rw [← integral_indicator (hs.prod ht), ← integral_congr_ae he,
    ← RESID10.covariance_pair_representative hv hF hr u w]
  exact THX006.covariance_pair hv.aestronglyMeasurable
    ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv) u w

end SFLean.Full.W.RESID208
