module

public import SFLean.W.RESID10.KernelPair
public import SFLean.W.THX006.Ensemble

@[expose] public section

noncomputable section

open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID10

variable {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
  {ν : Measure A} {μ : Measure Ω} [SFinite ν] [SFinite μ]

omit [SFinite μ] in
theorem representative_square_integrable {v : Ω → Lp ℂ 2 ν} {F : Ω → A → ℂ}
    (hv : MemLp v 2 μ) (hF : StronglyMeasurable (Function.uncurry F))
    (hrep : ∀ᵐ z ∂μ, v z =ᵐ[ν] F z) :
    Integrable (fun zx : Ω × A => ‖F zx.1 zx.2‖ ^ 2) (μ.prod ν) := by
  have hm : StronglyMeasurable (fun zx : Ω × A => ‖F zx.1 zx.2‖ ^ 2) := hF.norm.pow 2
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨?_, ?_⟩
  · filter_upwards [hrep] with z hz
    exact ((Lp.memLp (v z)).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).congr
      (hz.mono fun x hx => by dsimp only; rw [hx])
  · apply ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv).congr
    filter_upwards [hrep] with z hz
    simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (SFLean.Full.W.THW008.l2_norm_sq_integral ν (v z)).trans
      (integral_congr_ae (hz.mono fun x hx => by dsimp only; rw [hx]))

theorem representative_kernel_integrable {v : Ω → Lp ℂ 2 ν} {F : Ω → A → ℂ}
    (hv : MemLp v 2 μ) (hF : StronglyMeasurable (Function.uncurry F))
    (hrep : ∀ᵐ z ∂μ, v z =ᵐ[ν] F z) :
    ∀ᵐ x ∂ν, ∀ᵐ y ∂ν,
      Integrable (fun z => F z x * star (F z y)) μ := by
  have hs : ∀ᵐ x ∂ν, MemLp (fun z => F z x) 2 μ := by
    filter_upwards [(representative_square_integrable hv hF hrep).prod_left_ae] with x hx
    exact (memLp_two_iff_integrable_sq_norm
      ((hF.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable)).mpr hx
  filter_upwards [hs] with x hx
  filter_upwards [hs] with y hy
  exact memLp_one_iff_integrable.mp (hx.mul hy.star)

theorem representative_kernel_measurable (F : Ω → A → ℂ)
    (hF : StronglyMeasurable (Function.uncurry F)) :
    StronglyMeasurable (fun xy : A × A => ∫ z, F z xy.1 * star (F z xy.2) ∂μ) := by
  have hm : StronglyMeasurable (fun zxy : Ω × (A × A) =>
      F zxy.1 zxy.2.1 * star (F zxy.1 zxy.2.2)) :=
    (hF.comp_measurable
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      ((hF.comp_measurable
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).star)
  exact hm.integral_prod_left'

theorem integral_count_kernel {B : Type*} [MeasurableSpace B] {η : Measure B} [SFinite η]
    {f : ℕ × B → ℂ} (hi : Integrable f (Measure.count.prod η)) :
    (∫ z, f z ∂Measure.count.prod η) = ∫ y, ∑' n, f (n,y) ∂η := by
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards [hi.prod_left_ae] with y hy
  simpa using integral_countable hy

open SFLean.Full.Thermal.Energy

theorem covariance_eq_stateOperator_of_kernel {g : Geometry} {j : ℕ}
    {v : Ω → Scalar g j} {F : Ω → Config j → ℂ} (hv : MemLp v 2 μ)
    (hF : StronglyMeasurable (Function.uncurry F))
    (hrep : ∀ᵐ z ∂μ, v z =ᵐ[configLaw g j] F z)
    {τ : State g j} (hτ : spectralStateValid τ)
    (hK : ∀ᵐ X ∂configLaw g j, ∀ᵐ Y ∂configLaw g j,
      stateKernel τ X Y = ∫ z, F z X * star (F z Y) ∂μ) :
    SFLean.Full.W.THX006.covariance μ v = SFLean.Full.W.THX002.stateOperator τ := by
  let := SFLean.Full.W.THW008.configLaw_sigmaFinite g j
  have hk : ∀ᵐ XY ∂(configLaw g j).prod (configLaw g j),
      stateKernel τ XY.1 XY.2 = ∫ z, F z XY.1 * star (F z XY.2) ∂μ :=
    (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (SFLean.Full.W.THX002.stateKernel_measurable τ)
        (representative_kernel_measurable F hF).measurable)).mpr hK
  apply ContinuousLinearMap.ext
  intro w
  apply ext_inner_left ℂ
  intro u
  rw [covariance_pair_representative hv hF hrep,
    SFLean.Full.W.THX002.stateOperator_pair hτ,
    SFLean.Full.W.THX002.statePair_kernel_integral hτ]
  apply integral_congr_ae
  filter_upwards [hk] with XY hXY
  rw [hXY]

end SFLean.Full.W.RESID10
