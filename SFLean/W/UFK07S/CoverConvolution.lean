module

public import SFLean.W.UFK07S.CutDensity

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators Classical

namespace SFLean.Full.W.UFK07S
open SFLean.Full.Defs.Paths

def survival {X : Type} (H : Set X) (p : Time → X) : ℝ≥0∞ :=
  if ∀ u, p u ∈ H then 1 else 0

theorem measurable_survival {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (H : Set X) (hH : IsOpen H) :
    Measurable (fun p : C(Time, X) => survival H p) := by
  unfold survival
  apply Measurable.ite _ measurable_const measurable_const
  simpa only [range_subset_iff] using
    (ContinuousMap.isOpen_setOfPred_range_subset hH).measurableSet

theorem survival_split {X : Type} (H : Set X) (s t : Duration) (p : Time → X) :
    survival H p = survival H (fun u => p (prefixTime s t u)) *
      survival H (fun u => p (suffixTime s t u)) := by
  have he : (∀ u, p u ∈ H) ↔
      (∀ u, p (prefixTime s t u) ∈ H) ∧ (∀ u, p (suffixTime s t u) ∈ H) := by
    constructor
    · intro h
      exact ⟨fun u => h _, fun u => h _⟩
    · rintro ⟨hl, hr⟩ u
      rcases SLW042.time_covered s t u with ⟨v, rfl⟩ | ⟨v, rfl⟩
      · exact hl v
      · exact hr v
  unfold survival
  rw [he]
  split_ifs <;> simp_all

variable {ι : Type} [Fintype ι]

def coverExpectation (κ : ι → ℝ) (H : Set (ι → ℝ)) (t : Duration) (x y : ι → ℝ) : ℝ≥0∞ :=
  ∫⁻ b, survival H (rawPath κ t x y b) ∂bridgeFamilyLaw ι

def coverKilledMass (κ : ι → ℝ) (H : Set (ι → ℝ)) (t : Duration) (x y : ι → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (coverDensity κ t x y) * coverExpectation κ H t x y

theorem measurable_raw_survival (κ : ι → ℝ) (H : Set (ι → ℝ)) (hH : IsOpen H)
    (t : Duration) (x y : ι → ℝ) :
    Measurable (fun b => survival H (rawPath κ t x y b)) :=
  (measurable_survival H hH).comp ((continuous_rawPath κ t).measurable.comp
    (show Measurable (fun b : BridgeFamily ι => ((x,y),b)) from
      measurable_const.prodMk measurable_id))

theorem measurable_coverExpectation (κ : ι → ℝ) (H : Set (ι → ℝ)) (hH : IsOpen H)
    (t : Duration) : Measurable (fun p : (ι → ℝ) × (ι → ℝ) =>
      coverExpectation κ H t p.1 p.2) := by
  let : IsProbabilityMeasure (bridgeFamilyLaw ι) := bridgeFamily_probability ι
  exact ((measurable_survival H hH).comp (continuous_rawPath κ t).measurable).lintegral_prod_right'

theorem measurable_coverKilledMass (κ : ι → ℝ) (H : Set (ι → ℝ)) (hH : IsOpen H)
    (t : Duration) : Measurable (fun p : (ι → ℝ) × (ι → ℝ) =>
      coverKilledMass κ H t p.1 p.2) := by
  unfold coverKilledMass coverDensity scalarDensity
  exact (by fun_prop : Measurable (fun p : (ι → ℝ) × (ι → ℝ) =>
    ENNReal.ofReal (∏ i, (4*Real.pi*κ i*t.val)^(-1/2 : ℝ)*
      Real.exp (-(p.2 i-p.1 i)^2/(4*κ i*t.val))))).mul
      (measurable_coverExpectation κ H hH t)

theorem coverExpectation_split (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (H : Set (ι → ℝ)) (hH : IsOpen H) (s t : Duration) (x y : ι → ℝ) :
    coverExpectation κ H (addDuration s t) x y =
      ∫⁻ z, coverExpectation κ H s x z * coverExpectation κ H t z y ∂cutLaw κ s t x y := by
  let : IsProbabilityMeasure (bridgeFamilyLaw ι) := bridgeFamily_probability ι
  let : IsProbabilityMeasure (cutGaussian ι (PATH018.cutTime s t)) := by
    unfold cutGaussian
    infer_instance
  let A (z : ι → ℝ) := coverExpectation κ H s x z * coverExpectation κ H t z y
  have hA : Measurable A :=
    ((measurable_coverExpectation κ H hH s).comp
      (show Measurable (fun z : ι → ℝ => (x,z)) from measurable_const.prodMk measurable_id)).mul
      ((measurable_coverExpectation κ H hH t).comp
        (show Measurable (fun z : ι → ℝ => (z,y)) from measurable_id.prodMk measurable_const))
  let F (p : (ι → ℝ) × (C(Time, ι → ℝ) × C(Time, ι → ℝ))) :=
    survival H p.2.1 * survival H p.2.2
  have hF : Measurable F :=
    ((measurable_survival H hH).comp (measurable_fst.comp measurable_snd)).mul
      ((measurable_survival H hH).comp (measurable_snd.comp measurable_snd))
  have hp : Measurable (splitPath (ι := ι) s t) := by
    unfold splitPath
    exact ((continuous_eval_const _).prodMk ((ContinuousMap.continuous_precomp _).prodMk
      (ContinuousMap.continuous_precomp _))).measurable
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
      apply lintegral_congr
      intro b
      exact survival_split H s t _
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
            survival H (rawPath κ s x (cutPosition κ s t x y q.1) q.2) *
              coverExpectation κ H t (cutPosition κ s t x y q.1) y := by
        dsimp only [F, splitFromIndependent, coverExpectation]
        exact lintegral_const_mul _ (measurable_raw_survival κ H hH t _ y)
      simp_rw [he]
      rw [lintegral_prod _]
      · apply lintegral_congr
        intro z
        dsimp only [A, coverExpectation]
        exact lintegral_mul_const _ (measurable_raw_survival κ H hH s x _)
      · exact (hF.comp hi).lintegral_prod_right'.aemeasurable.congr
          (ae_of_all _ fun q => he q)
    _ = _ := by
      change _ = ∫⁻ z, A z ∂cutLaw κ s t x y
      rw [cutLaw, lintegral_map hA (by unfold cutPosition cutMean; fun_prop)]

theorem coverKilledMass_convolution (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (H : Set (ι → ℝ)) (hH : IsOpen H) (s t : Duration) (x y : ι → ℝ) :
    coverKilledMass κ H (addDuration s t) x y =
      ∫⁻ z, coverKilledMass κ H s x z * coverKilledMass κ H t z y ∂coverLaw ι := by
  have hA : Measurable (fun z : ι → ℝ => coverExpectation κ H s x z * coverExpectation κ H t z y) :=
    ((measurable_coverExpectation κ H hH s).comp
      (show Measurable (fun z : ι → ℝ => (x,z)) from measurable_const.prodMk measurable_id)).mul
      ((measurable_coverExpectation κ H hH t).comp
        (show Measurable (fun z : ι → ℝ => (z,y)) from measurable_id.prodMk measurable_const))
  unfold coverKilledMass
  rw [coverExpectation_split κ hκ H hH]
  change ENNReal.ofReal (coverDensity κ (addDuration s t) x y) •
    (∫⁻ z, coverExpectation κ H s x z * coverExpectation κ H t z y ∂cutLaw κ s t x y) = _
  rw [← lintegral_smul_measure, weighted_cutLaw κ hκ]
  rw [lintegral_withDensity_eq_lintegral_mul _ (by unfold coverDensity scalarDensity; fun_prop) hA]
  apply lintegral_congr
  intro z
  dsimp only [Pi.mul_apply]
  ring

end SFLean.Full.W.UFK07S
