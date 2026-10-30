module

public import SFLean.W.UFK16O.Kernel
public import SFLean.W.UFK12S.Action

@[expose] public section

/-! Gaussian smoothing bounds, kernel pairings dominated by the Gaussian, and the integral
action of the zero-potential evolution on an arbitrary open set. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK16O

open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Cauchy–Schwarz along one Gaussian probability row. -/
theorem gauss_row_sq_le (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (τ : Duration)
    (e : Euclidean ι → ℝ≥0∞) (he : Measurable e) (z : Euclidean ι) :
    (∫⁻ y, ENNReal.ofReal (gaussianDensity ι κ τ z y) * e y ∂euclideanLaw ι) ^ 2 ≤
      ∫⁻ y, ENNReal.ofReal (gaussianDensity ι κ τ z y) * e y ^ 2 ∂euclideanLaw ι := by
  have ham : Measurable (fun y => ENNReal.ofReal (gaussianDensity ι κ τ z y)) :=
    measurable_gauss_left κ τ z
  have h1 : ∫⁻ y, ENNReal.ofReal (gaussianDensity ι κ τ z y) ∂euclideanLaw ι = 1 :=
    UFK15S.gaussianDensity_lintegral κ hκ τ z
  have hb : Measurable (fun y => ENNReal.ofReal (gaussianDensity ι κ τ z y) * e y ^ 2) :=
    ham.mul (he.pow_const 2)
  have hh : ∫⁻ y, (ENNReal.ofReal (gaussianDensity ι κ τ z y)) ^ (1/2 : ℝ) *
        (ENNReal.ofReal (gaussianDensity ι κ τ z y) * e y ^ 2) ^ (1/2 : ℝ) ∂euclideanLaw ι ≤
      (∫⁻ y, ENNReal.ofReal (gaussianDensity ι κ τ z y) ∂euclideanLaw ι) ^ (1/2 : ℝ) *
        (∫⁻ y, ENNReal.ofReal (gaussianDensity ι κ τ z y) * e y ^ 2 ∂euclideanLaw ι) ^
          (1/2 : ℝ) :=
    ENNReal.lintegral_mul_norm_pow_le ham.aemeasurable hb.aemeasurable
      (by norm_num) (by norm_num) (by norm_num)
  have heq : ∀ a b : ℝ≥0∞, a ^ (1/2 : ℝ) * (a * b ^ 2) ^ (1/2 : ℝ) = a * b := by
    intro a b
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2), ← mul_assoc,
      ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hsq : ∀ c : ℝ≥0∞, (c ^ (1/2 : ℝ)) ^ 2 = c := by
    intro c
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  simp only [heq, h1, ENNReal.one_rpow, one_mul] at hh
  calc
    _ ≤ ((∫⁻ y, ENNReal.ofReal (gaussianDensity ι κ τ z y) * e y ^ 2 ∂euclideanLaw ι) ^
        (1/2 : ℝ)) ^ 2 := pow_le_pow_left₀ zero_le hh 2
    _ = _ := hsq _

/-- Gaussian smoothing is an L² contraction, in lintegral form. -/
theorem gauss_smooth_sq_le (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (τ : Duration)
    (e : Euclidean ι → ℝ≥0∞) (he : Measurable e) :
    ∫⁻ z, (∫⁻ y, ENNReal.ofReal (gaussianDensity ι κ τ z y) * e y ∂euclideanLaw ι) ^ 2
      ∂euclideanLaw ι ≤ ∫⁻ y, e y ^ 2 ∂euclideanLaw ι := by
  let : SigmaFinite (euclideanLaw ι) := euclideanLaw_sigmaFinite
  calc
    _ ≤ ∫⁻ z, ∫⁻ y, ENNReal.ofReal (gaussianDensity ι κ τ z y) * e y ^ 2
        ∂euclideanLaw ι ∂euclideanLaw ι :=
      lintegral_mono fun z => gauss_row_sq_le κ hκ τ e he z
    _ = ∫⁻ y, ∫⁻ z, ENNReal.ofReal (gaussianDensity ι κ τ z y) * e y ^ 2
        ∂euclideanLaw ι ∂euclideanLaw ι := by
      have hp : Measurable (fun p : Euclidean ι × Euclidean ι =>
          ENNReal.ofReal (gaussianDensity ι κ τ p.1 p.2) * e p.2 ^ 2) :=
        (measurable_gauss κ τ).mul ((he.comp measurable_snd).pow_const 2)
      exact lintegral_lintegral_swap hp.aemeasurable
    _ = ∫⁻ y, e y ^ 2 ∂euclideanLaw ι := by
      apply lintegral_congr
      intro y
      have hm : Measurable (fun x => ENNReal.ofReal (gaussianDensity ι κ τ x y)) :=
        measurable_gauss_right κ τ y
      rw [lintegral_mul_const (e y ^ 2) hm, gaussianDensity_lintegral_left κ hκ τ y, one_mul]

theorem l2_lintegral_lt_top (g : EuclideanL2 ι) :
    ∫⁻ y, ‖(g : Euclidean ι → ℂ) y‖ₑ ^ 2 ∂euclideanLaw ι < ⊤ := by
  have h := (Lp.memLp g).eLpNorm_lt_top
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
    (Lp.aestronglyMeasurable g)] at h
  simpa using h

theorem gauss_smooth_l2_lt_top (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (τ : Duration)
    (g : EuclideanL2 ι) :
    ∫⁻ z, (∫⁻ y, ENNReal.ofReal (gaussianDensity ι κ τ z y) *
      ‖(g : Euclidean ι → ℂ) y‖ₑ ∂euclideanLaw ι) ^ 2 ∂euclideanLaw ι < ⊤ :=
  (gauss_smooth_sq_le κ hκ τ _ (Lp.stronglyMeasurable g).measurable.enorm).trans_lt
    (l2_lintegral_lt_top g)

/-- The integral action of a Gaussian-dominated kernel is square integrable. -/
theorem action_memLp (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (τ : Duration)
    (k : Euclidean ι → Euclidean ι → ℂ)
    (hk : Measurable (fun z : Euclidean ι × Euclidean ι => k z.1 z.2))
    (hkb : ∀ x y, ‖k x y‖ ≤ gaussianDensity ι κ τ x y) (g : EuclideanL2 ι) :
    MemLp (fun z => ∫ y, k z y * (g : Euclidean ι → ℂ) y ∂euclideanLaw ι) 2
      (euclideanLaw ι) := by
  let : SigmaFinite (euclideanLaw ι) := euclideanLaw_sigmaFinite
  have hsm : StronglyMeasurable (fun z : Euclidean ι × Euclidean ι =>
      k z.1 z.2 * (g : Euclidean ι → ℂ) z.2) :=
    (hk.mul ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)).stronglyMeasurable
  have hae : AEStronglyMeasurable
      (fun z => ∫ y, k z y * (g : Euclidean ι → ℂ) y ∂euclideanLaw ι) (euclideanLaw ι) :=
    hsm.integral_prod_right'.aestronglyMeasurable
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num) hae]
  have hptw : ∀ z, ‖∫ y, k z y * (g : Euclidean ι → ℂ) y ∂euclideanLaw ι‖ₑ ≤
      ∫⁻ y, ENNReal.ofReal (gaussianDensity ι κ τ z y) *
        ‖(g : Euclidean ι → ℂ) y‖ₑ ∂euclideanLaw ι := by
    intro z
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => ?_)
    rw [enorm_mul]
    gcongr
    rw [← ofReal_norm_eq_enorm]
    exact ENNReal.ofReal_le_ofReal (hkb z y)
  calc
    _ ≤ ∫⁻ z, (∫⁻ y, ENNReal.ofReal (gaussianDensity ι κ τ z y) *
        ‖(g : Euclidean ι → ℂ) y‖ₑ ∂euclideanLaw ι) ^ 2 ∂euclideanLaw ι := by
      apply lintegral_mono
      intro z
      simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
      gcongr
      exact hptw z
    _ < ⊤ := gauss_smooth_l2_lt_top κ hκ τ g

/-- Absolute integrability and the Schur bound for the Gaussian endpoint pairing. -/
theorem gaussPair (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (τ : Duration) (f g : EuclideanL2 ι) :
    Integrable (fun z : Euclidean ι × Euclidean ι =>
      gaussianDensity ι κ τ z.1 z.2 * (‖g z.1‖ * ‖f z.2‖))
      ((euclideanLaw ι).prod (euclideanLaw ι)) ∧
    ∫ z, gaussianDensity ι κ τ z.1 z.2 * (‖g z.1‖ * ‖f z.2‖)
      ∂((euclideanLaw ι).prod (euclideanLaw ι)) ≤ ‖g‖ * ‖f‖ := by
  let μ := euclideanLaw ι
  let : SFinite μ := by unfold μ euclideanLaw; infer_instance
  let a : Euclidean ι × Euclidean ι → ℝ := fun z => gaussianDensity ι κ τ z.1 z.2
  have ha : Measurable a := (SFLean.Full.W.HFKA03.gaussianDensity_continuous κ τ).measurable
  have ha0 (z : Euclidean ι × Euclidean ι) : 0 ≤ a z :=
    SFLean.Full.W.HFKA.gaussianDensity_nonneg ι κ hκ τ z.1 z.2
  let d := fun z => ENNReal.ofReal (a z)
  have hd : Measurable d := ha.ennreal_ofReal
  let Q := (μ.prod μ).withDensity d
  have hfst : MeasurePreserving Prod.fst Q μ :=
    UFK15S.kernel_fst_preserving μ d hd (UFK15S.gaussianDensity_lintegral κ hκ τ)
  have hsnd : MeasurePreserving Prod.snd Q μ :=
    UFK15S.kernel_snd_preserving μ d hd (fun x => by
      simpa only [d, a, gaussianDensity, sub_sq_comm] using
        UFK15S.gaussianDensity_lintegral κ hκ τ x)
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
  refine ⟨hintbase, ?_⟩
  change (∫ z, a z * (‖g z.1‖ * ‖f z.2‖) ∂μ.prod μ) ≤ _
  rw [heq]
  exact UFK15S.integral_endpoint_norms_le μ Q hfst hsnd f g

/-- Kernel pairings dominated by a multiple of the Gaussian. -/
theorem kernelPair_of_le (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (τ : Duration)
    (k : Euclidean ι → Euclidean ι → ℂ)
    (hk : Measurable (fun z : Euclidean ι × Euclidean ι => k z.1 z.2))
    (C : ℝ) (hC : 0 ≤ C) (hkb : ∀ x y, ‖k x y‖ ≤ C * gaussianDensity ι κ τ x y)
    (f g : EuclideanL2 ι) :
    Integrable (kernelPair (euclideanLaw ι) k f g)
      ((euclideanLaw ι).prod (euclideanLaw ι)) ∧
    ‖∫ z, kernelPair (euclideanLaw ι) k f g z
      ∂((euclideanLaw ι).prod (euclideanLaw ι))‖ ≤ C * (‖f‖ * ‖g‖) := by
  obtain ⟨hint, hle⟩ := gaussPair κ hκ τ f g
  have hm : StronglyMeasurable (kernelPair (euclideanLaw ι) k f g) := by
    unfold kernelPair
    exact (((continuous_star.measurable.comp
      ((Lp.stronglyMeasurable g).measurable.comp measurable_fst)).mul hk).mul
      ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)).stronglyMeasurable
  have hdom : ∀ z, ‖kernelPair (euclideanLaw ι) k f g z‖ ≤
      C * (gaussianDensity ι κ τ z.1 z.2 * (‖g z.1‖ * ‖f z.2‖)) := by
    intro z
    simp only [kernelPair, norm_mul, norm_star]
    calc
      ‖g z.1‖ * ‖k z.1 z.2‖ * ‖f z.2‖ ≤ ‖g z.1‖ * (C * gaussianDensity ι κ τ z.1 z.2) *
          ‖f z.2‖ := by
        gcongr
        exact hkb z.1 z.2
      _ = _ := by ring
  have hI : Integrable (kernelPair (euclideanLaw ι) k f g)
      ((euclideanLaw ι).prod (euclideanLaw ι)) :=
    (hint.const_mul C).mono' hm.aestronglyMeasurable (Eventually.of_forall hdom)
  refine ⟨hI, ?_⟩
  calc
    _ ≤ ∫ z, ‖kernelPair (euclideanLaw ι) k f g z‖
        ∂((euclideanLaw ι).prod (euclideanLaw ι)) := norm_integral_le_integral_norm _
    _ ≤ ∫ z, C * (gaussianDensity ι κ τ z.1 z.2 * (‖g z.1‖ * ‖f z.2‖))
        ∂((euclideanLaw ι).prod (euclideanLaw ι)) :=
      integral_mono_ae hI.norm (hint.const_mul C) (Eventually.of_forall hdom)
    _ = C * ∫ z, gaussianDensity ι κ τ z.1 z.2 * (‖g z.1‖ * ‖f z.2‖)
        ∂((euclideanLaw ι).prod (euclideanLaw ι)) := integral_const_mul _ _
    _ ≤ C * (‖g‖ * ‖f‖) := mul_le_mul_of_nonneg_left hle hC
    _ = C * (‖f‖ * ‖g‖) := by ring

/-- The zero-potential evolution acts by its kernel, on every open set. -/
theorem zk_action_ae (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) {G : Set (Euclidean ι)} (hG : IsOpen G)
    (P₀ : ℝ → Operators.physicalSpace (euclideanFormDomain ι G) →L[ℂ]
      Operators.physicalSpace (euclideanFormDomain ι G))
    (hpair : SFLean.Full.Contrib.HFKA05.KernelPairingStatement (euclideanLaw ι)
      (euclideanFormDomain ι G) (euclideanKernel ι κ G (fun _ => 0)) P₀)
    (τ : Duration) (f : Operators.physicalSpace (euclideanFormDomain ι G)) :
    (fun x => (P₀ τ.val f : EuclideanL2 ι) x) =ᵐ[euclideanLaw ι]
      fun x => ∫ y, zk κ G τ x y * (f : EuclideanL2 ι) y ∂euclideanLaw ι := by
  let : SigmaFinite (euclideanLaw ι) := euclideanLaw_sigmaFinite
  have hf := action_memLp κ hκ τ (zk κ G τ) (zk_measurable κ hG τ) (zk_norm_le κ hκ hG τ)
    (f : EuclideanL2 ι)
  have hmem : hf.toLp _ ∈ Operators.physicalSpace (euclideanFormDomain ι G) := by
    apply (HFKA02.space_eq_supported hG).ge
    filter_upwards [hf.coeFn_toLp] with x hx
    intro hout
    rw [hx]
    simp only [zk_zero_left κ G τ x _ hout, zero_mul, integral_zero]
  exact UFK12S.kernelAction_ae_of_pairing (euclideanLaw ι) (euclideanFormDomain ι G)
    (euclideanKernel ι κ G (fun _ => 0)) P₀ hpair τ f hf hmem

end SFLean.Full.W.UFK16O
