module

public import SFLean.W.RESID04.Separation
public import SFLean.W.RESID04.StateTests
public import SFLean.W.RESID10.RepresentativeKernel

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.RESID203

open SFLean.Full.Thermal.Energy

variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
  {μ : Measure Ω} {ν : Measure A} [SFinite μ] [SFinite ν]

theorem representative_kernel_test_integrable
    {v : Ω → Lp ℂ 2 ν} {F : Ω → A → ℂ}
    (hv : MemLp v 2 μ) (hF : StronglyMeasurable (Function.uncurry F))
    (hrep : ∀ᵐ z ∂μ, v z =ᵐ[ν] F z) (u w : Lp ℂ 2 ν) :
    Integrable (fun xy : A × A => star (u xy.1) *
      (∫ z, F z xy.1 * star (F z xy.2) ∂μ) * w xy.2) (ν.prod ν) := by
  apply (RESID10.representative_pair_integrable hv hF hrep u w).integral_prod_right.congr
  filter_upwards [] with xy
  calc
    _ = ∫ z, (star (u xy.1) * (F z xy.1 * star (F z xy.2))) * w xy.2 ∂μ := by
      congr 1
      ext z
      ring
    _ = _ := by rw [integral_mul_const, integral_const_mul]

theorem scalar_covariance_kernel {g : Geometry} {j : ℕ}
    {v : Ω → Scalar g j} {F : Ω → Config j → ℂ}
    (hv : MemLp v 2 μ) (hF : StronglyMeasurable (Function.uncurry F))
    (hrep : ∀ᵐ z ∂μ, v z =ᵐ[configLaw g j] F z)
    {ρ : State g j} (hρ : spectralStateValid ρ)
    (hp : ∀ u w : Scalar g j, statePair ρ u w =
      ∫ z, inner ℂ u (v z) * inner ℂ (v z) w ∂μ) :
    ∀ᵐ X ∂configLaw g j, ∀ᵐ Y ∂configLaw g j,
      stateKernel ρ X Y = ∫ z, F z X * star (F z Y) ∂μ := by
  let := THW008.configLaw_sigmaFinite g j
  have htest (u w : Scalar g j) : statePair ρ u w =
      ∫ xy : Config j × Config j, star (u xy.1) *
        (∫ z, F z xy.1 * star (F z xy.2) ∂μ) * w xy.2
        ∂(configLaw g j).prod (configLaw g j) := by
    rw [hp, ← THX006.covariance_pair hv.aestronglyMeasurable
      ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv)]
    exact RESID10.covariance_pair_representative hv hF hrep u w
  have hrect (s t : Set (Config j)) (hs : MeasurableSet s)
      (hμs : configLaw g j s ≠ ⊤) (ht : MeasurableSet t)
      (hμt : configLaw g j t ≠ ⊤) :
      IntegrableOn (fun xy : Config j × Config j =>
        ∫ z, F z xy.1 * star (F z xy.2) ∂μ)
        (s ×ˢ t) ((configLaw g j).prod (configLaw g j)) ∧
      (∫ xy in s ×ˢ t, (∫ z, F z xy.1 * star (F z xy.2) ∂μ)
        ∂(configLaw g j).prod (configLaw g j)) =
        statePair ρ (indicatorConstLp 2 hs hμs (1 : ℂ))
          (indicatorConstLp 2 ht hμt (1 : ℂ)) := by
    have he := RESID04.indicator_tests_ae (configLaw g j) (configLaw g j)
      s t hs ht hμs hμt
      (fun xy : Config j × Config j => ∫ z, F z xy.1 * star (F z xy.2) ∂μ)
    have hi := (representative_kernel_test_integrable hv hF hrep
      (indicatorConstLp 2 hs hμs (1 : ℂ))
      (indicatorConstLp 2 ht hμt (1 : ℂ))).congr he
    refine ⟨(integrable_indicator_iff (hs.prod ht)).mp hi, ?_⟩
    rw [htest, integral_congr_ae he, integral_indicator (hs.prod ht)]
  apply RESID04.local_kernel_eq_of_rectangles
    (f := fun xy : Config j × Config j => stateKernel ρ xy.1 xy.2)
    (h := fun xy : Config j × Config j => ∫ z, F z xy.1 * star (F z xy.2) ∂μ)
  · intro s t hs hμs ht hμt
    exact (RESID04.state_kernel_rectangle hρ s t hs hμs ht hμt).1
  · intro s t hs hμs ht hμt
    exact (hrect s t hs hμs ht hμt).1
  · intro s t hs hμs ht hμt
    exact (RESID04.state_kernel_rectangle hρ s t hs hμs ht hμt).2.trans
      (hrect s t hs hμs ht hμt).2.symm

end SFLean.Full.W.RESID203
