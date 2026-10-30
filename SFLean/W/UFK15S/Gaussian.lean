module

public import SFLean.W.UFK15.EuclideanFieldGrowth
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK15S
open SFLean.Full.Contrib.BHYP

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem gaussian_factor_eq_pdf (a : ℝ) (ha : 0 < a) (m x : ℝ) :
    Real.rpow (4 * Real.pi * a) (-1 / 2 : ℝ) *
      Real.exp (-(x - m)^2 / (4 * a)) =
      gaussianPDFReal m (Real.toNNReal (2 * a)) x := by
  rw [gaussianPDFReal_def]
  simp only [Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * a)]
  change (4 * Real.pi * a) ^ (-1 / 2 : ℝ) * _ = _
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring,
    Real.rpow_neg (by positivity : 0 ≤ 4 * Real.pi * a), ← Real.sqrt_eq_rpow]
  rw [show 2 * Real.pi * (2 * a) = 4 * Real.pi * a by ring,
    show 2 * (2 * a) = 4 * a by ring]

omit [DecidableEq ι] in
theorem gaussianDensity_integral (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (t : Defs.Paths.Duration)
    (x : Euclidean ι) : ∫ y, gaussianDensity ι κ t x y ∂euclideanLaw ι = 1 := by
  have hpdf (x y : Euclidean ι) : gaussianDensity ι κ t x y =
      ∏ i, gaussianPDFReal (x i) (Real.toNNReal (2 * (κ i * t.val))) (y i) := by
    unfold gaussianDensity
    apply Finset.prod_congr rfl
    intro i _
    simpa only [mul_assoc] using
      gaussian_factor_eq_pdf (κ i * t.val) (mul_pos (hκ i) t.property) (x i) (y i)
  have hmp : MeasurePreserving (WithLp.toLp 2 : (ι → ℝ) → Euclidean ι)
      (Measure.pi (fun _ : ι => (MeasureTheory.volume : Measure ℝ))) (euclideanLaw ι) := by
    simpa only [euclideanLaw, (EuclideanSpace.basisFun ι ℝ).addHaar_eq_volume,
      MeasureTheory.volume_pi] using PiLp.volume_preserving_toLp ι
  rw [← hmp.integral_comp (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding (fun y => gaussianDensity ι κ t x y)]
  simp_rw [hpdf]
  change (∫ y : ι → ℝ, ∏ i, gaussianPDFReal (x i)
      (Real.toNNReal (2 * (κ i * t.val))) (y i)
      ∂Measure.pi (fun _ : ι => (MeasureTheory.volume : Measure ℝ))) = 1
  rw [integral_fintype_prod_eq_prod]
  have hv (i : ι) : Real.toNNReal (2 * (κ i * t.val)) ≠ 0 := by
    apply ne_of_gt
    exact Real.toNNReal_pos.mpr (mul_pos (by norm_num) (mul_pos (hκ i) t.property))
  simp only [integral_gaussianPDFReal_eq_one _ (hv _), Finset.prod_const_one]

theorem gaussianDensity_lintegral (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (t : Defs.Paths.Duration) (x : Euclidean ι) :
    ∫⁻ y, ENNReal.ofReal (gaussianDensity ι κ t x y) ∂euclideanLaw ι = 1 := by
  rw [← ENNReal.toReal_eq_one_iff]
  rw [← integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (SFLean.Full.W.HFKA.gaussianDensity_nonneg ι κ hκ t x))
    (((SFLean.Full.W.HFKA03.gaussianDensity_continuous κ t).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable)]
  exact gaussianDensity_integral κ hκ t x

theorem kernel_fst_preserving {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (d : X × X → ℝ≥0∞) (hd : Measurable d)
    (hm : ∀ x, ∫⁻ y, d (x,y) ∂μ = 1) :
    MeasurePreserving Prod.fst ((μ.prod μ).withDensity d) μ := by
  refine ⟨measurable_fst, ?_⟩
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF measurable_fst,
    lintegral_withDensity_eq_lintegral_mul _ hd
      (show Measurable (fun z : X × X => F z.1) from hF.comp measurable_fst)]
  simp only [Pi.mul_apply]
  rw [lintegral_prod _
    (show AEMeasurable (fun z : X × X => d z * F z.1) (μ.prod μ) from
      (hd.mul (hF.comp measurable_fst)).aemeasurable)]
  apply lintegral_congr
  intro x
  change (∫⁻ y, d (x, y) * F x ∂μ) = F x
  rw [lintegral_mul_const _ (show Measurable (fun y => d (x, y)) from
    hd.comp (measurable_const.prodMk measurable_id)), hm x, one_mul]

theorem kernel_snd_preserving {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (d : X × X → ℝ≥0∞) (hd : Measurable d)
    (hm : ∀ x, ∫⁻ y, d (y,x) ∂μ = 1) :
    MeasurePreserving Prod.snd ((μ.prod μ).withDensity d) μ := by
  refine ⟨measurable_snd, ?_⟩
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF measurable_snd,
    lintegral_withDensity_eq_lintegral_mul _ hd
      (show Measurable (fun z : X × X => F z.2) from hF.comp measurable_snd)]
  simp only [Pi.mul_apply]
  rw [lintegral_prod_symm _
    (show AEMeasurable (fun z : X × X => d z * F z.2) (μ.prod μ) from
      (hd.mul (hF.comp measurable_snd)).aemeasurable)]
  apply lintegral_congr
  intro x
  change (∫⁻ y, d (y, x) * F x ∂μ) = F x
  rw [lintegral_mul_const _ (show Measurable (fun y => d (y, x)) from
    hd.comp (measurable_id.prodMk measurable_const)), hm x, one_mul]

theorem integral_endpoint_norms_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (Q : Measure (X × X)) (hfst : MeasurePreserving Prod.fst Q μ)
    (hsnd : MeasurePreserving Prod.snd Q μ) (f g : Lp ℂ 2 μ) :
    ∫ z, ‖g z.1‖ * ‖f z.2‖ ∂Q ≤ ‖g‖ * ‖f‖ := by
  have hn (v : Lp ℂ 2 μ) (p : X × X → X) (hp : MeasurePreserving p Q μ) :
      ∫ z, ‖v (p z)‖ ^ (2 : ℝ) ∂Q = ‖v‖ ^ 2 := by
    simp only [Real.rpow_two]
    have hint : (∫ z, ‖v (p z)‖ ^ 2 ∂Q) = ∫ x, ‖v x‖ ^ 2 ∂μ := by
      have he := integral_map hp.measurable.aemeasurable
        (show AEStronglyMeasurable (fun x => ‖v x‖ ^ 2) (Measure.map p Q) from by
          rw [hp.map_eq]
          exact ((Lp.stronglyMeasurable v).norm.pow 2).aestronglyMeasurable)
      rw [hp.map_eq] at he
      exact he.symm
    rw [hint]
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
      ← integral_re (L2.integrable_inner v v)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => (norm_sq_eq_re_inner (𝕜 := ℂ) (v x))
  have hf : MemLp (fun z : X × X => f z.2) (ENNReal.ofReal (2:ℝ)) Q := by
    simpa only [ENNReal.ofReal_ofNat, Function.comp_def] using (Lp.memLp f).comp_measurePreserving hsnd
  have hg : MemLp (fun z : X × X => g z.1) (ENNReal.ofReal (2:ℝ)) Q := by
    simpa only [ENNReal.ofReal_ofNat, Function.comp_def] using (Lp.memLp g).comp_measurePreserving hfst
  have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hg hf
  rw [hn g Prod.fst hfst, hn f Prod.snd hsnd] at hcs
  simpa only [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)] using hcs

theorem EuclideanGaussianSchurStatement_holds :
    SFLean.Full.Contrib.UFK15.EuclideanGaussianSchurStatement := by
  intro ι _ _ κ hκ t k _hkmeas hkbound f g hi
  let μ := euclideanLaw ι
  let : SFinite μ := by unfold μ euclideanLaw; infer_instance
  let a : Euclidean ι × Euclidean ι → ℝ := fun z => gaussianDensity ι κ t z.1 z.2
  have ha : Measurable a := (SFLean.Full.W.HFKA03.gaussianDensity_continuous κ t).measurable
  have ha0 (z : Euclidean ι × Euclidean ι) : 0 ≤ a z :=
    SFLean.Full.W.HFKA.gaussianDensity_nonneg ι κ hκ t z.1 z.2
  let d := fun z => ENNReal.ofReal (a z)
  have hd : Measurable d := ha.ennreal_ofReal
  let Q := (μ.prod μ).withDensity d
  have hfst : MeasurePreserving Prod.fst Q μ :=
    kernel_fst_preserving μ d hd (gaussianDensity_lintegral κ hκ t)
  have hsnd : MeasurePreserving Prod.snd Q μ :=
    kernel_snd_preserving μ d hd (fun x => by
      simpa only [d, a, gaussianDensity, sub_sq_comm] using gaussianDensity_lintegral κ hκ t x)
  have hf : MemLp (fun z : Euclidean ι × Euclidean ι => f z.2) 2 Q := by
    simpa only [Function.comp_def] using (Lp.memLp f).comp_measurePreserving hsnd
  have hg : MemLp (fun z : Euclidean ι × Euclidean ι => g z.1) 2 Q := by
    simpa only [Function.comp_def] using (Lp.memLp g).comp_measurePreserving hfst
  have hintQ : Integrable (fun z : Euclidean ι × Euclidean ι => ‖g z.1‖ * ‖f z.2‖) Q :=
    hg.norm.integrable_mul hf.norm
  have hifin : ∀ᵐ z ∂μ.prod μ, d z < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hintbase : Integrable (fun z => a z * (‖g z.1‖ * ‖f z.2‖)) (μ.prod μ) := by
    have h := (integrable_withDensity_iff_integrable_smul' hd hifin).mp hintQ
    simpa only [d, ENNReal.toReal_ofReal (ha0 _), smul_eq_mul] using h
  have heq : (∫ z, a z * (‖g z.1‖ * ‖f z.2‖) ∂μ.prod μ) =
      ∫ z, ‖g z.1‖ * ‖f z.2‖ ∂Q := by
    symm
    have h := integral_withDensity_eq_integral_toReal_smul hd hifin
      (fun z : Euclidean ι × Euclidean ι => ‖g z.1‖ * ‖f z.2‖)
    simpa only [d, ENNReal.toReal_ofReal (ha0 _), smul_eq_mul] using h
  calc
    ‖∫ z, kernelPair μ (Function.curry k) f g z ∂μ.prod μ‖ ≤
        ∫ z, ‖kernelPair μ (Function.curry k) f g z‖ ∂μ.prod μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z, a z * (‖g z.1‖ * ‖f z.2‖) ∂μ.prod μ := by
      apply integral_mono_ae hi.norm hintbase
      apply Eventually.of_forall
      intro z
      simp only [kernelPair, Function.curry_apply, norm_mul, norm_star]
      calc
        ‖g z.1‖ * ‖k z‖ * ‖f z.2‖ ≤ ‖g z.1‖ * a z * ‖f z.2‖ := by
          gcongr
          exact hkbound z
        _ = a z * (‖g z.1‖ * ‖f z.2‖) := by ring
    _ = ∫ z, ‖g z.1‖ * ‖f z.2‖ ∂Q := heq
    _ ≤ ‖g‖ * ‖f‖ := integral_endpoint_norms_le μ Q hfst hsnd f g
    _ = ‖f‖ * ‖g‖ := mul_comm _ _

end SFLean.Full.W.UFK15S
