module

public import SFLean.W.UFK07S.CoverConvolution

@[expose] public section

/-! Bridge splitting on the Euclidean cover for arbitrary measurable path functionals.
This generalizes the survival-only splitting of UFK07S to products of functionals of the
prefix and suffix pieces. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK19O
open SFLean.Full.Defs.Paths SFLean.Full.W.UFK07S

variable {ι : Type} [Fintype ι]

/-- Product of a prefix functional and a suffix functional of one path. -/
def splitF (s t : Duration) (F₁ F₂ : C(Time, ι → ℝ) → ℝ≥0∞) (p : C(Time, ι → ℝ)) : ℝ≥0∞ :=
  F₁ (splitPath s t p).2.1 * F₂ (splitPath s t p).2.2

/-- Normalized bridge expectation of a path functional on the cover. -/
def coverE (κ : ι → ℝ) (F : C(Time, ι → ℝ) → ℝ≥0∞) (t : Duration) (x y : ι → ℝ) : ℝ≥0∞ :=
  ∫⁻ b, F (rawPath κ t x y b) ∂bridgeFamilyLaw ι

/-- Unnormalized bridge mass of a path functional on the cover. -/
def coverM (κ : ι → ℝ) (F : C(Time, ι → ℝ) → ℝ≥0∞) (t : Duration) (x y : ι → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (coverDensity κ t x y) * coverE κ F t x y

theorem measurable_splitPath (s t : Duration) : Measurable (splitPath (ι := ι) s t) := by
  unfold splitPath
  exact ((continuous_eval_const _).prodMk ((ContinuousMap.continuous_precomp _).prodMk
    (ContinuousMap.continuous_precomp _))).measurable

theorem measurable_splitF (s t : Duration) {F₁ F₂ : C(Time, ι → ℝ) → ℝ≥0∞}
    (hF₁ : Measurable F₁) (hF₂ : Measurable F₂) : Measurable (splitF s t F₁ F₂) :=
  ((hF₁.comp (measurable_fst.comp measurable_snd)).mul
    (hF₂.comp (measurable_snd.comp measurable_snd))).comp (measurable_splitPath s t)

theorem measurable_raw_functional (κ : ι → ℝ) {F : C(Time, ι → ℝ) → ℝ≥0∞}
    (hF : Measurable F) (t : Duration) (x y : ι → ℝ) :
    Measurable (fun b => F (rawPath κ t x y b)) :=
  hF.comp ((continuous_rawPath κ t).measurable.comp
    (show Measurable (fun b : BridgeFamily ι => ((x,y),b)) from
      measurable_const.prodMk measurable_id))

theorem measurable_coverE (κ : ι → ℝ) {F : C(Time, ι → ℝ) → ℝ≥0∞} (hF : Measurable F)
    (t : Duration) : Measurable (fun p : (ι → ℝ) × (ι → ℝ) => coverE κ F t p.1 p.2) := by
  let : IsProbabilityMeasure (bridgeFamilyLaw ι) := bridgeFamily_probability ι
  exact (hF.comp (continuous_rawPath κ t).measurable).lintegral_prod_right'

theorem measurable_coverM (κ : ι → ℝ) {F : C(Time, ι → ℝ) → ℝ≥0∞} (hF : Measurable F)
    (t : Duration) : Measurable (fun p : (ι → ℝ) × (ι → ℝ) => coverM κ F t p.1 p.2) := by
  unfold coverM coverDensity scalarDensity
  exact (by fun_prop : Measurable (fun p : (ι → ℝ) × (ι → ℝ) =>
    ENNReal.ofReal (∏ i, (4*Real.pi*κ i*t.val)^(-1/2 : ℝ)*
      Real.exp (-(p.2 i-p.1 i)^2/(4*κ i*t.val))))).mul (measurable_coverE κ hF t)

theorem coverE_split (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    {F₁ F₂ : C(Time, ι → ℝ) → ℝ≥0∞} (hF₁ : Measurable F₁) (hF₂ : Measurable F₂)
    (s t : Duration) (x y : ι → ℝ) :
    coverE κ (splitF s t F₁ F₂) (addDuration s t) x y =
      ∫⁻ z, coverE κ F₁ s x z * coverE κ F₂ t z y ∂cutLaw κ s t x y := by
  let : IsProbabilityMeasure (bridgeFamilyLaw ι) := bridgeFamily_probability ι
  let : IsProbabilityMeasure (cutGaussian ι (PATH018.cutTime s t)) := by
    unfold cutGaussian
    infer_instance
  let A (z : ι → ℝ) := coverE κ F₁ s x z * coverE κ F₂ t z y
  have hA : Measurable A :=
    ((measurable_coverE κ hF₁ s).comp
      (show Measurable (fun z : ι → ℝ => (x,z)) from measurable_const.prodMk measurable_id)).mul
      ((measurable_coverE κ hF₂ t).comp
        (show Measurable (fun z : ι → ℝ => (z,y)) from measurable_id.prodMk measurable_const))
  let F (p : (ι → ℝ) × (C(Time, ι → ℝ) × C(Time, ι → ℝ))) := F₁ p.2.1 * F₂ p.2.2
  have hF : Measurable F :=
    (hF₁.comp (measurable_fst.comp measurable_snd)).mul
      (hF₂.comp (measurable_snd.comp measurable_snd))
  have hp : Measurable (splitPath (ι := ι) s t) := measurable_splitPath s t
  have hb : Measurable (rawPath κ (addDuration s t) x y) :=
    (continuous_rawPath κ _).measurable.comp
      (show Measurable (fun b : BridgeFamily ι => ((x,y),b)) from
        measurable_const.prodMk measurable_id)
  have hi : Measurable (splitFromIndependent κ s t x y) := by
    have hc : Continuous (fun p : ((ι → ℝ) × BridgeFamily ι) × BridgeFamily ι =>
        cutPosition κ s t x y p.1.1) := by unfold cutPosition cutMean; fun_prop
    exact (hc.prodMk
      (((continuous_rawPath κ s).comp
        ((continuous_const.prodMk hc).prodMk (continuous_snd.comp continuous_fst))).prodMk
        ((continuous_rawPath κ t).comp ((hc.prodMk continuous_const).prodMk continuous_snd)))).measurable
  calc
    _ = ∫⁻ p, F p ∂(((bridgeFamilyLaw ι).map (rawPath κ (addDuration s t) x y)).map
        (splitPath s t)) := by
      rw [lintegral_map hF hp]
      have hmap := lintegral_map (μ := bridgeFamilyLaw ι) (hF.comp hp) hb
      dsimp only [Function.comp_def] at hmap
      rw [hmap]
      rfl
    _ = ∫⁻ p, F (splitFromIndependent κ s t x y p)
        ∂(((cutGaussian ι (PATH018.cutTime s t)).prod (bridgeFamilyLaw ι)).prod
          (bridgeFamilyLaw ι)) := by
      rw [normalized_split_law κ hκ, lintegral_map hF hi]
    _ = ∫⁻ z, A (cutPosition κ s t x y z) ∂cutGaussian ι (PATH018.cutTime s t) := by
      rw [lintegral_prod (fun p => F (splitFromIndependent κ s t x y p))
        (μ := (cutGaussian ι (PATH018.cutTime s t)).prod (bridgeFamilyLaw ι))
        (ν := bridgeFamilyLaw ι) (hF.comp hi).aemeasurable]
      have he (q : (ι → ℝ) × BridgeFamily ι) :
          (∫⁻ b, F (splitFromIndependent κ s t x y (q,b)) ∂bridgeFamilyLaw ι) =
            F₁ (rawPath κ s x (cutPosition κ s t x y q.1) q.2) *
              coverE κ F₂ t (cutPosition κ s t x y q.1) y := by
        dsimp only [F, splitFromIndependent, coverE]
        exact lintegral_const_mul _ (measurable_raw_functional κ hF₂ t _ y)
      simp_rw [he]
      rw [lintegral_prod _]
      · apply lintegral_congr
        intro z
        dsimp only [A, coverE]
        exact lintegral_mul_const _ (measurable_raw_functional κ hF₁ s x _)
      · exact (hF.comp hi).lintegral_prod_right'.aemeasurable.congr
          (ae_of_all _ fun q => he q)
    _ = _ := by
      change _ = ∫⁻ z, A z ∂cutLaw κ s t x y
      rw [cutLaw, lintegral_map hA (by unfold cutPosition cutMean; fun_prop)]

theorem coverM_convolution (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    {F₁ F₂ : C(Time, ι → ℝ) → ℝ≥0∞} (hF₁ : Measurable F₁) (hF₂ : Measurable F₂)
    (s t : Duration) (x y : ι → ℝ) :
    coverM κ (splitF s t F₁ F₂) (addDuration s t) x y =
      ∫⁻ z, coverM κ F₁ s x z * coverM κ F₂ t z y ∂coverLaw ι := by
  have hA : Measurable (fun z : ι → ℝ => coverE κ F₁ s x z * coverE κ F₂ t z y) :=
    ((measurable_coverE κ hF₁ s).comp
      (show Measurable (fun z : ι → ℝ => (x,z)) from measurable_const.prodMk measurable_id)).mul
      ((measurable_coverE κ hF₂ t).comp
        (show Measurable (fun z : ι → ℝ => (z,y)) from measurable_id.prodMk measurable_const))
  unfold coverM
  rw [coverE_split κ hκ hF₁ hF₂]
  change ENNReal.ofReal (coverDensity κ (addDuration s t) x y) •
    (∫⁻ z, coverE κ F₁ s x z * coverE κ F₂ t z y ∂cutLaw κ s t x y) = _
  rw [← lintegral_smul_measure, weighted_cutLaw κ hκ]
  rw [lintegral_withDensity_eq_lintegral_mul _ (by unfold coverDensity scalarDensity; fun_prop) hA]
  apply lintegral_congr
  intro z
  dsimp only [Pi.mul_apply]
  ring

end SFLean.Full.W.UFK19O
