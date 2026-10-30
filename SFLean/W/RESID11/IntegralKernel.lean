module

public import SFLean.W.THX002.KernelPair
public import SFLean.W.THX006.JetReconstruction
public import SFLean.W.THW007.Multiplier

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Classical MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.RESID11

open SFLean.Full.Thermal.Energy SFLean.Full.W.THX006

theorem scalar_abs_pair_le {g : Geometry} {n : ℕ} (u v : Scalar g n) :
    (∫ X, ‖u X‖ * ‖v X‖ ∂configLaw g n) ≤ ‖u‖ * ‖v‖ := by
  have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa using Lp.memLp u) (by simpa using Lp.memLp v)
  simpa only [Real.rpow_two, SFLean.Full.W.THW025.scalar_norm_sq_integral,
    show (1 : ℝ) / 2 = 1/2 from rfl, ← Real.sqrt_eq_rpow,
    Real.sqrt_sq (norm_nonneg _)] using hh

def scalarPairField {g : Geometry} {n : ℕ} (u v w : Scalar g n)
    (T : Config n × Config n) : ℂ :=
  star (u T.1) * v T.1 * star (v T.2) * w T.2

theorem scalarPairField_integrable {g : Geometry} {n : ℕ} (u v w : Scalar g n) :
    Integrable (scalarPairField u v w) ((configLaw g n).prod (configLaw g n)) := by
  let := SFLean.Full.W.THW008.configLaw_sigmaFinite g n
  convert (SFLean.Full.W.THW007.scalar_pair_integrable u v).mul_prod
    (SFLean.Full.W.THW007.scalar_pair_integrable v w) using 1
  ext T
  simp only [scalarPairField]
  ring

theorem scalarPairField_norm_integral {g : Geometry} {n : ℕ} (u v w : Scalar g n) :
    (∫ T, ‖scalarPairField u v w T‖ ∂(configLaw g n).prod (configLaw g n)) ≤
      (‖u‖ * ‖w‖) * ‖v‖^2 := by
  let := SFLean.Full.W.THW008.configLaw_sigmaFinite g n
  have he : (fun T => ‖scalarPairField u v w T‖) =
      (fun T : Config n × Config n => (‖u T.1‖ * ‖v T.1‖) * (‖v T.2‖ * ‖w T.2‖)) := by
    funext T
    simp only [scalarPairField, norm_mul, norm_star]
    ring
  rw [he, integral_prod_mul (fun X : Config n => ‖u X‖ * ‖v X‖)
    (fun Y : Config n => ‖v Y‖ * ‖w Y‖)]
  calc
    _ ≤ (‖u‖ * ‖v‖) * (‖v‖ * ‖w‖) :=
      mul_le_mul (scalar_abs_pair_le u v) (scalar_abs_pair_le v w)
        (integral_nonneg (fun X => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

theorem scalarPairField_integral {g : Geometry} {n : ℕ} (u v w : Scalar g n) :
    (∫ T, scalarPairField u v w T ∂(configLaw g n).prod (configLaw g n)) =
      inner ℂ u v * inner ℂ v w := by
  let := SFLean.Full.W.THW008.configLaw_sigmaFinite g n
  have he : scalarPairField u v w =
      (fun T : Config n × Config n => (star (u T.1) * v T.1) * (star (v T.2) * w T.2)) := by
    funext T
    simp only [scalarPairField]
    ring
  rw [he, integral_prod_mul (fun X : Config n => star (u X) * v X)
    (fun Y : Config n => star (v Y) * w Y), ← SFLean.Full.W.THW007.scalar_inner_integral,
    ← SFLean.Full.W.THW007.scalar_inner_integral]

variable {Ω : Type*} [MeasurableSpace Ω] {η : Measure Ω} [SigmaFinite η]
  {g : Geometry} {n : ℕ} {v : Ω → Scalar g n} {F : Ω × Config n → ℂ}

omit [SigmaFinite η] in
theorem represented_norm_integrable (hF : StronglyMeasurable F) (hv : MemLp v 2 η)
    (hr : ∀ᵐ s ∂η, ∀ᵐ X ∂configLaw g n, v s X = F (s,X)) :
    Integrable (fun P => ‖F P‖^2) (η.prod (configLaw g n)) := by
  let := SFLean.Full.W.THW008.configLaw_sigmaFinite g n
  apply (integrable_prod_iff (hF.norm.pow 2).aestronglyMeasurable).mpr
  refine ⟨?_, ?_⟩
  · filter_upwards [hr] with s hs
    exact (SFLean.Full.W.THX002.scalar_norm_sq_integrable (v s)).congr
      (Filter.Eventually.mono hs (fun X hX => congrArg (fun z : ℂ => ‖z‖^2) hX))
  · apply ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv).congr
    filter_upwards [hr] with s hs
    rw [← SFLean.Full.W.THW025.scalar_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [hs] with X hX
    simp only [Pi.pow_apply, hX, Real.norm_of_nonneg (sq_nonneg _)]

theorem representedGram_integrable_ae (hF : StronglyMeasurable F) (hv : MemLp v 2 η)
    (hr : ∀ᵐ s ∂η, ∀ᵐ X ∂configLaw g n, v s X = F (s,X)) :
    ∀ᵐ X ∂configLaw g n, ∀ᵐ Y ∂configLaw g n,
      Integrable (fun s => F (s,X) * star (F (s,Y))) η := by
  let := SFLean.Full.W.THW008.configLaw_sigmaFinite g n
  have hi := (represented_norm_integrable hF hv hr).prod_left_ae
  have hm (X : Config n) : StronglyMeasurable (fun s => F (s,X)) :=
    hF.comp_measurable (measurable_id.prodMk measurable_const)
  filter_upwards [hi] with X hX
  filter_upwards [hi] with Y hY
  have hx : MemLp (fun s => F (s,X)) 2 η :=
    (memLp_two_iff_integrable_sq_norm (hm X).aestronglyMeasurable).mpr hX
  have hy : MemLp (fun s => F (s,Y)) 2 η :=
    (memLp_two_iff_integrable_sq_norm (hm Y).aestronglyMeasurable).mpr hY
  exact memLp_one_iff_integrable.mp (hx.mul hy.star)

def testedField (F : Ω × Config n → ℂ) (u w : Scalar g n)
    (P : Ω × (Config n × Config n)) : ℂ :=
  star (u P.2.1) * F (P.1,P.2.1) * star (F (P.1,P.2.2)) * w P.2.2

theorem testedField_measurable (hF : StronglyMeasurable F) (u w : Scalar g n) :
    Measurable (testedField F u w) := by
  exact (((((Lp.stronglyMeasurable u).comp_measurable
    (measurable_fst.comp measurable_snd)).star.mul
      (hF.comp_measurable (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))).mul
      (hF.comp_measurable (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).star).mul
      ((Lp.stronglyMeasurable w).comp_measurable (measurable_snd.comp measurable_snd))).measurable

omit [SigmaFinite η] in
theorem testedField_eq_ae
    (hr : ∀ᵐ s ∂η, ∀ᵐ X ∂configLaw g n, v s X = F (s,X)) (u w : Scalar g n) :
    ∀ᵐ s ∂η, (fun T => testedField F u w (s,T)) =ᵐ[(configLaw g n).prod (configLaw g n)]
      scalarPairField u (v s) w := by
  let := SFLean.Full.W.THW008.configLaw_sigmaFinite g n
  filter_upwards [hr] with s hs
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs,
    Measure.quasiMeasurePreserving_snd.ae hs] with T hX hY
  simp only [testedField, scalarPairField, ← hX, ← hY]

omit [SigmaFinite η] in
theorem testedField_integrable (hF : StronglyMeasurable F) (hv : MemLp v 2 η)
    (hr : ∀ᵐ s ∂η, ∀ᵐ X ∂configLaw g n, v s X = F (s,X)) (u w : Scalar g n) :
    Integrable (testedField F u w) (η.prod ((configLaw g n).prod (configLaw g n))) := by
  let := SFLean.Full.W.THW008.configLaw_sigmaFinite g n
  have hm : AEStronglyMeasurable (testedField F u w)
      (η.prod ((configLaw g n).prod (configLaw g n))) :=
    (testedField_measurable hF u w).stronglyMeasurable.aestronglyMeasurable
  apply (integrable_prod_iff hm).mpr
  refine ⟨?_, ?_⟩
  · filter_upwards [testedField_eq_ae hr u w] with s hs
    exact (scalarPairField_integrable u (v s) w).congr hs.symm
  · apply (((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv).const_mul
      (‖u‖ * ‖w‖)).mono' hm.norm.integral_prod_right'
    filter_upwards [testedField_eq_ae hr u w] with s hs
    have he : (∫ T, ‖testedField F u w (s,T)‖ ∂(configLaw g n).prod (configLaw g n)) =
        ∫ T, ‖scalarPairField u (v s) w T‖ ∂(configLaw g n).prod (configLaw g n) :=
      integral_congr_ae (hs.mono (fun T hT => congrArg norm hT))
    rw [Real.norm_of_nonneg (integral_nonneg (fun T => norm_nonneg _)), he]
    exact scalarPairField_norm_integral u (v s) w

theorem covariance_pair_of_integral_kernel (hF : StronglyMeasurable F) (hv : MemLp v 2 η)
    (hr : ∀ᵐ s ∂η, ∀ᵐ X ∂configLaw g n, v s X = F (s,X))
    {ρ : State g n} (hρ : spectralStateValid ρ)
    (hK : ∀ᵐ X ∂configLaw g n, ∀ᵐ Y ∂configLaw g n,
      (∫ s, F (s,X) * star (F (s,Y)) ∂η) = stateKernel ρ X Y)
    (u w : Scalar g n) : inner ℂ u (covariance η v w) = statePair ρ u w := by
  let := SFLean.Full.W.THW008.configLaw_sigmaFinite g n
  have hi := testedField_integrable hF hv hr u w
  have hKi : Measurable (fun T : Config n × Config n =>
      ∫ s, F (s,T.1) * star (F (s,T.2)) ∂η) := by
    have hG : StronglyMeasurable (fun P : Ω × (Config n × Config n) =>
        F (P.1,P.2.1) * star (F (P.1,P.2.2))) :=
      (hF.comp_measurable (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
        (hF.comp_measurable (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).star
    exact (hG.integral_prod_left' (μ := η)).measurable
  have hKprod : ∀ᵐ T ∂(configLaw g n).prod (configLaw g n),
      (∫ s, F (s,T.1) * star (F (s,T.2)) ∂η) = stateKernel ρ T.1 T.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hKi
      (SFLean.Full.W.THX002.stateKernel_measurable ρ))).mpr hK
  rw [covariance_pair hv.aestronglyMeasurable
    ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv),
    SFLean.Full.W.THX002.statePair_kernel_integral hρ]
  calc
    _ = ∫ s, ∫ T, testedField F u w (s,T)
        ∂(configLaw g n).prod (configLaw g n) ∂η := by
      apply integral_congr_ae
      filter_upwards [testedField_eq_ae hr u w] with s hs
      exact (scalarPairField_integral u (v s) w).symm.trans (integral_congr_ae hs.symm)
    _ = ∫ T, ∫ s, testedField F u w (s,T) ∂η
        ∂(configLaw g n).prod (configLaw g n) := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hKprod] with T hT
      simp only [testedField]
      have he (s : Ω) : star (u T.1) * F (s,T.1) * star (F (s,T.2)) * w T.2 =
          star (u T.1) * (F (s,T.1) * star (F (s,T.2))) * w T.2 := by ring
      simp_rw [he]
      rw [integral_mul_const, integral_const_mul, hT]

end SFLean.Full.W.RESID11
