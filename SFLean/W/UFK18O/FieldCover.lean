module

public import SFLean.W.UFK07S.CoverConvolution
public import SFLean.W.UFK12S.PathSplit

@[expose] public section

/-! Weighted (bounded-field) bridge expectation on the Euclidean cover and its
Chapman--Kolmogorov identity, from the proved arbitrary-rate bridge split. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK18O
open SFLean.Full.Defs.Paths SFLean.Full.Contrib.BHYP SFLean.Full.W.UFK07S

variable {ι : Type} [Fintype ι]

/-- The exit-killed field weight of a cover path, as an extended nonnegative real. -/
def fieldWeight (H : Set (ι → ℝ)) (W : (ι → ℝ) → ℝ) (t : Duration)
    (p : C(Time, ι → ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (pathWeight H W t p)

theorem measurable_fieldWeight (H : Set (ι → ℝ)) (hH : IsOpen H) (W : (ι → ℝ) → ℝ)
    (hW : Measurable W) (M : ℝ) (hb : ∀ x, |W x| ≤ M) (t : Duration) :
    Measurable (fun p : C(Time, ι → ℝ) => fieldWeight H W t p) :=
  (HFKA.measurable_pathWeight H hH W hW M hb t).ennreal_ofReal

theorem fieldWeight_split (H : Set (ι → ℝ)) (W : (ι → ℝ) → ℝ)
    (hW : Measurable W) (M : ℝ) (hb : ∀ x, |W x| ≤ M) (s t : Duration)
    (p : C(Time, ι → ℝ)) :
    fieldWeight H W (addDuration s t) p =
      fieldWeight H W s (splitPath s t p).2.1 * fieldWeight H W t (splitPath s t p).2.2 := by
  unfold fieldWeight
  rw [UFK12S.pathWeight_split H W hW M hb s t p,
    ENNReal.ofReal_mul (HFKA.pathWeight_nonneg H W s _)]
  rfl

def fieldExpectation (κ : ι → ℝ) (H : Set (ι → ℝ)) (W : (ι → ℝ) → ℝ) (t : Duration)
    (x y : ι → ℝ) : ℝ≥0∞ :=
  ∫⁻ b, fieldWeight H W t (rawPath κ t x y b) ∂bridgeFamilyLaw ι

def fieldMass (κ : ι → ℝ) (H : Set (ι → ℝ)) (W : (ι → ℝ) → ℝ) (t : Duration)
    (x y : ι → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (coverDensity κ t x y) * fieldExpectation κ H W t x y

theorem measurable_raw_fieldWeight (κ : ι → ℝ) (H : Set (ι → ℝ)) (hH : IsOpen H)
    (W : (ι → ℝ) → ℝ) (hW : Measurable W) (M : ℝ) (hb : ∀ x, |W x| ≤ M)
    (t : Duration) (x y : ι → ℝ) :
    Measurable (fun b => fieldWeight H W t (rawPath κ t x y b)) :=
  (measurable_fieldWeight H hH W hW M hb t).comp ((continuous_rawPath κ t).measurable.comp
    (show Measurable (fun b : BridgeFamily ι => ((x,y),b)) from
      measurable_const.prodMk measurable_id))

theorem measurable_fieldExpectation (κ : ι → ℝ) (H : Set (ι → ℝ)) (hH : IsOpen H)
    (W : (ι → ℝ) → ℝ) (hW : Measurable W) (M : ℝ) (hb : ∀ x, |W x| ≤ M)
    (t : Duration) : Measurable (fun p : (ι → ℝ) × (ι → ℝ) =>
      fieldExpectation κ H W t p.1 p.2) := by
  let : IsProbabilityMeasure (bridgeFamilyLaw ι) := bridgeFamily_probability ι
  exact ((measurable_fieldWeight H hH W hW M hb t).comp
    (continuous_rawPath κ t).measurable).lintegral_prod_right'

theorem measurable_fieldMass (κ : ι → ℝ) (H : Set (ι → ℝ)) (hH : IsOpen H)
    (W : (ι → ℝ) → ℝ) (hW : Measurable W) (M : ℝ) (hb : ∀ x, |W x| ≤ M)
    (t : Duration) : Measurable (fun p : (ι → ℝ) × (ι → ℝ) =>
      fieldMass κ H W t p.1 p.2) := by
  unfold fieldMass coverDensity scalarDensity
  exact (by fun_prop : Measurable (fun p : (ι → ℝ) × (ι → ℝ) =>
    ENNReal.ofReal (∏ i, (4*Real.pi*κ i*t.val)^(-1/2 : ℝ)*
      Real.exp (-(p.2 i-p.1 i)^2/(4*κ i*t.val))))).mul
      (measurable_fieldExpectation κ H hH W hW M hb t)

theorem fieldExpectation_split (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (H : Set (ι → ℝ)) (hH : IsOpen H) (W : (ι → ℝ) → ℝ) (hW : Measurable W)
    (M : ℝ) (hb : ∀ x, |W x| ≤ M) (s t : Duration) (x y : ι → ℝ) :
    fieldExpectation κ H W (addDuration s t) x y =
      ∫⁻ z, fieldExpectation κ H W s x z * fieldExpectation κ H W t z y
        ∂cutLaw κ s t x y := by
  let : IsProbabilityMeasure (bridgeFamilyLaw ι) := bridgeFamily_probability ι
  let : IsProbabilityMeasure (cutGaussian ι (PATH018.cutTime s t)) := by
    unfold cutGaussian
    infer_instance
  let A (z : ι → ℝ) := fieldExpectation κ H W s x z * fieldExpectation κ H W t z y
  have hA : Measurable A :=
    ((measurable_fieldExpectation κ H hH W hW M hb s).comp
      (show Measurable (fun z : ι → ℝ => (x,z)) from measurable_const.prodMk measurable_id)).mul
      ((measurable_fieldExpectation κ H hH W hW M hb t).comp
        (show Measurable (fun z : ι → ℝ => (z,y)) from measurable_id.prodMk measurable_const))
  let F (p : (ι → ℝ) × (C(Time, ι → ℝ) × C(Time, ι → ℝ))) :=
    fieldWeight H W s p.2.1 * fieldWeight H W t p.2.2
  have hF : Measurable F :=
    ((measurable_fieldWeight H hH W hW M hb s).comp (measurable_fst.comp measurable_snd)).mul
      ((measurable_fieldWeight H hH W hW M hb t).comp (measurable_snd.comp measurable_snd))
  have hp : Measurable (splitPath (ι := ι) s t) := by
    unfold splitPath
    exact ((continuous_eval_const _).prodMk ((ContinuousMap.continuous_precomp _).prodMk
      (ContinuousMap.continuous_precomp _))).measurable
  have hbm : Measurable (rawPath κ (addDuration s t) x y) :=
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
      have hmap := lintegral_map (μ := bridgeFamilyLaw ι) (hF.comp hp) hbm
      dsimp only [Function.comp_def] at hmap
      rw [hmap]
      apply lintegral_congr
      intro b
      exact fieldWeight_split H W hW M hb s t _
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
            fieldWeight H W s (rawPath κ s x (cutPosition κ s t x y q.1) q.2) *
              fieldExpectation κ H W t (cutPosition κ s t x y q.1) y := by
        dsimp only [F, splitFromIndependent, fieldExpectation]
        exact lintegral_const_mul _ (measurable_raw_fieldWeight κ H hH W hW M hb t _ y)
      simp_rw [he]
      rw [lintegral_prod _]
      · apply lintegral_congr
        intro z
        dsimp only [A, fieldExpectation]
        exact lintegral_mul_const _ (measurable_raw_fieldWeight κ H hH W hW M hb s x _)
      · exact (hF.comp hi).lintegral_prod_right'.aemeasurable.congr
          (ae_of_all _ fun q => he q)
    _ = _ := by
      change _ = ∫⁻ z, A z ∂cutLaw κ s t x y
      rw [cutLaw, lintegral_map hA (by unfold cutPosition cutMean; fun_prop)]

theorem fieldMass_convolution (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (H : Set (ι → ℝ)) (hH : IsOpen H) (W : (ι → ℝ) → ℝ) (hW : Measurable W)
    (M : ℝ) (hb : ∀ x, |W x| ≤ M) (s t : Duration) (x y : ι → ℝ) :
    fieldMass κ H W (addDuration s t) x y =
      ∫⁻ z, fieldMass κ H W s x z * fieldMass κ H W t z y ∂coverLaw ι := by
  have hA : Measurable (fun z : ι → ℝ =>
      fieldExpectation κ H W s x z * fieldExpectation κ H W t z y) :=
    ((measurable_fieldExpectation κ H hH W hW M hb s).comp
      (show Measurable (fun z : ι → ℝ => (x,z)) from measurable_const.prodMk measurable_id)).mul
      ((measurable_fieldExpectation κ H hH W hW M hb t).comp
        (show Measurable (fun z : ι → ℝ => (z,y)) from measurable_id.prodMk measurable_const))
  unfold fieldMass
  rw [fieldExpectation_split κ hκ H hH W hW M hb]
  change ENNReal.ofReal (coverDensity κ (addDuration s t) x y) •
    (∫⁻ z, fieldExpectation κ H W s x z * fieldExpectation κ H W t z y ∂cutLaw κ s t x y) = _
  rw [← lintegral_smul_measure, weighted_cutLaw κ hκ]
  rw [lintegral_withDensity_eq_lintegral_mul _ (by unfold coverDensity scalarDensity; fun_prop) hA]
  apply lintegral_congr
  intro z
  dsimp only [Pi.mul_apply]
  ring

end SFLean.Full.W.UFK18O
