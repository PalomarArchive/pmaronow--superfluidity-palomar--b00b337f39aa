module

public import SFLean.W.UFK07S.Periodization

@[expose] public section

/-! Bridge splitting with a nonnegative weight evaluated at the cut point.
This extends the UFK07S killed-mass convolution by one marked time. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators Classical

namespace SFLean.Full.W.UFK22O
open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths SFLean.Full.W.UFK07S

variable {ι : Type} [Fintype ι]

/-- Survival expectation of the cover bridge, marked by a weight at time `u`. -/
def coverMarkedExpectation (κ : ι → ℝ) (H : Set (ι → ℝ)) (W : (ι → ℝ) → ℝ≥0∞)
    (t : Duration) (u : Time) (x y : ι → ℝ) : ℝ≥0∞ :=
  ∫⁻ b, survival H (rawPath κ t x y b) * W (rawPath κ t x y b u) ∂bridgeFamilyLaw ι

def coverMarkedMass (κ : ι → ℝ) (H : Set (ι → ℝ)) (W : (ι → ℝ) → ℝ≥0∞)
    (t : Duration) (u : Time) (x y : ι → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (coverDensity κ t x y) * coverMarkedExpectation κ H W t u x y

theorem coverMarkedExpectation_split (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (H : Set (ι → ℝ)) (hH : IsOpen H) (W : (ι → ℝ) → ℝ≥0∞) (hW : Measurable W)
    (s t : Duration) (x y : ι → ℝ) :
    coverMarkedExpectation κ H W (addDuration s t) (PATH018.cutTime s t) x y =
      ∫⁻ z, coverExpectation κ H s x z * W z * coverExpectation κ H t z y
        ∂cutLaw κ s t x y := by
  let : IsProbabilityMeasure (bridgeFamilyLaw ι) := bridgeFamily_probability ι
  let : IsProbabilityMeasure (cutGaussian ι (PATH018.cutTime s t)) := by
    unfold cutGaussian
    infer_instance
  let A (z : ι → ℝ) := coverExpectation κ H s x z * W z * coverExpectation κ H t z y
  have hA : Measurable A :=
    (((measurable_coverExpectation κ H hH s).comp
      (show Measurable (fun z : ι → ℝ => (x,z)) from measurable_const.prodMk measurable_id)).mul
        hW).mul
      ((measurable_coverExpectation κ H hH t).comp
        (show Measurable (fun z : ι → ℝ => (z,y)) from measurable_id.prodMk measurable_const))
  let F (p : (ι → ℝ) × (C(Time, ι → ℝ) × C(Time, ι → ℝ))) :=
    survival H p.2.1 * W p.1 * survival H p.2.2
  have hF : Measurable F :=
    (((measurable_survival H hH).comp (measurable_fst.comp measurable_snd)).mul
      (hW.comp measurable_fst)).mul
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
        ((continuous_rawPath κ t).comp ((hc.prodMk continuous_const).prodMk
          continuous_snd)))).measurable
  calc
    _ = ∫⁻ p, F p ∂(((bridgeFamilyLaw ι).map (rawPath κ (addDuration s t) x y)).map
        (splitPath s t)) := by
      rw [lintegral_map hF hp]
      have hmap := lintegral_map (μ := bridgeFamilyLaw ι) (hF.comp hp) hb
      dsimp only [Function.comp_def] at hmap
      rw [hmap]
      apply lintegral_congr
      intro b
      have hs := survival_split H s t (rawPath κ (addDuration s t) x y b)
      change survival H (rawPath κ (addDuration s t) x y b) *
          W (rawPath κ (addDuration s t) x y b (PATH018.cutTime s t)) =
        survival H (fun u => rawPath κ (addDuration s t) x y b (prefixTime s t u)) *
          W (rawPath κ (addDuration s t) x y b (PATH018.cutTime s t)) *
          survival H (fun u => rawPath κ (addDuration s t) x y b (suffixTime s t u))
      rw [hs]
      ring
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
              W (cutPosition κ s t x y q.1) *
              coverExpectation κ H t (cutPosition κ s t x y q.1) y := by
        dsimp only [F, splitFromIndependent, coverExpectation]
        exact lintegral_const_mul _ (measurable_raw_survival κ H hH t _ y)
      simp_rw [he]
      rw [lintegral_prod _]
      · apply lintegral_congr
        intro z
        dsimp only [A, coverExpectation]
        rw [lintegral_mul_const _ ((measurable_raw_survival κ H hH s x _).mul_const _),
          lintegral_mul_const _ (measurable_raw_survival κ H hH s x _)]
      · exact (hF.comp hi).lintegral_prod_right'.aemeasurable.congr
          (ae_of_all _ fun q => he q)
    _ = _ := by
      change _ = ∫⁻ z, A z ∂cutLaw κ s t x y
      rw [cutLaw, lintegral_map hA (by unfold cutPosition cutMean; fun_prop)]

theorem coverMarkedMass_convolution (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (H : Set (ι → ℝ)) (hH : IsOpen H) (W : (ι → ℝ) → ℝ≥0∞) (hW : Measurable W)
    (s t : Duration) (x y : ι → ℝ) :
    coverMarkedMass κ H W (addDuration s t) (PATH018.cutTime s t) x y =
      ∫⁻ z, coverKilledMass κ H s x z * W z * coverKilledMass κ H t z y ∂coverLaw ι := by
  have hA : Measurable (fun z : ι → ℝ =>
      coverExpectation κ H s x z * W z * coverExpectation κ H t z y) :=
    (((measurable_coverExpectation κ H hH s).comp
      (show Measurable (fun z : ι → ℝ => (x,z)) from measurable_const.prodMk measurable_id)).mul
        hW).mul
      ((measurable_coverExpectation κ H hH t).comp
        (show Measurable (fun z : ι → ℝ => (z,y)) from measurable_id.prodMk measurable_const))
  unfold coverMarkedMass
  rw [coverMarkedExpectation_split κ hκ H hH W hW]
  change ENNReal.ofReal (coverDensity κ (addDuration s t) x y) •
    (∫⁻ z, coverExpectation κ H s x z * W z * coverExpectation κ H t z y
      ∂cutLaw κ s t x y) = _
  rw [← lintegral_smul_measure, weighted_cutLaw κ hκ]
  rw [lintegral_withDensity_eq_lintegral_mul _
    (by unfold coverDensity scalarDensity; fun_prop) hA]
  apply lintegral_congr
  intro z
  simp only [Pi.mul_apply, coverKilledMass]
  ring

variable [DecidableEq ι] {L : Operators.Length}

/-- The marked mass summed over every endpoint lift. -/
def latticeMarked (L : Operators.Length) (κ : ι → ℝ) (G : Set (Periodic ι L))
    (W : Periodic ι L → ℝ≥0∞) (t : Duration) (u : Time) (x y : ι → ℝ) : ℝ≥0∞ :=
  ∑' k : ι → ℤ, coverMarkedMass κ (coverDomain L G) (fun z => W (periodicProject ι L z))
    t u x (liftEndpoint ι L y k)

attribute [local irreducible] coverKilledMass coverExpectation latticeSum coverMarkedMass

theorem latticeMarked_convolution (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (hG : IsOpen G) (W : Periodic ι L → ℝ≥0∞) (hW : Measurable W)
    (s t : Duration) (x y : ι → ℝ) :
    latticeMarked L κ G W (addDuration s t) (PATH018.cutTime s t) x y =
      ∫⁻ z, latticeSum L κ G s x z * W (periodicProject ι L z) * latticeSum L κ G t z y
        ∂cellLaw ι L := by
  have hproj : Measurable (periodicProject ι L) := by unfold periodicProject; fun_prop
  have hWc : Measurable (fun z : ι → ℝ => W (periodicProject ι L z)) := hW.comp hproj
  have hm (u : Duration) := measurable_coverKilledMass κ _ (coverDomain_open hG) u
  have hl (u : Duration) := measurable_latticeSum κ G hG u
  have hrow : Measurable (fun z : ι → ℝ =>
      coverKilledMass κ (coverDomain L G) s x z * W (periodicProject ι L z) *
        latticeSum L κ G t z y) :=
    (((hm s).comp (show Measurable (fun z : ι → ℝ => (x,z)) from
      measurable_const.prodMk measurable_id)).mul hWc).mul
      ((hl t).comp (show Measurable (fun z : ι → ℝ => (z,y)) from
        measurable_id.prodMk measurable_const))
  have hterm (k : ι → ℤ) : Measurable (fun z : ι → ℝ =>
      coverKilledMass κ (coverDomain L G) s x z * W (periodicProject ι L z) *
        coverKilledMass κ (coverDomain L G) t z (liftEndpoint ι L y k)) :=
    (((hm s).comp (show Measurable (fun z : ι → ℝ => (x,z)) from
      measurable_const.prodMk measurable_id)).mul hWc).mul
      ((hm t).comp (show Measurable (fun z : ι → ℝ => (z,liftEndpoint ι L y k)) from
        measurable_id.prodMk measurable_const))
  have hcellterm (k : ι → ℤ) : Measurable (fun z : ι → ℝ =>
      coverKilledMass κ (coverDomain L G) s x (liftEndpoint ι L z k) *
        W (periodicProject ι L z) * latticeSum L κ G t z y) :=
    (((hm s).comp (show Measurable (fun z : ι → ℝ => (x,liftEndpoint ι L z k)) from
      measurable_const.prodMk (by unfold liftEndpoint; fun_prop))).mul hWc).mul
      ((hl t).comp (show Measurable (fun z : ι → ℝ => (z,y)) from
        measurable_id.prodMk measurable_const))
  calc
    _ = ∑' k : ι → ℤ, ∫⁻ z, coverKilledMass κ (coverDomain L G) s x z *
        W (periodicProject ι L z) *
        coverKilledMass κ (coverDomain L G) t z (liftEndpoint ι L y k) ∂coverLaw ι := by
      unfold latticeMarked
      simp_rw [coverMarkedMass_convolution κ hκ _ (coverDomain_open hG) _ hWc]
    _ = ∫⁻ z, ∑' k : ι → ℤ, coverKilledMass κ (coverDomain L G) s x z *
        W (periodicProject ι L z) *
        coverKilledMass κ (coverDomain L G) t z (liftEndpoint ι L y k) ∂coverLaw ι :=
      (lintegral_tsum fun k => (hterm k).aemeasurable).symm
    _ = ∫⁻ z, coverKilledMass κ (coverDomain L G) s x z * W (periodicProject ι L z) *
        latticeSum L κ G t z y ∂coverLaw ι := by
      simp only [latticeSum, ENNReal.tsum_mul_left]
    _ = ∑' k : ι → ℤ, ∫⁻ z, coverKilledMass κ (coverDomain L G) s x (liftEndpoint ι L z k) *
        W (periodicProject ι L (liftEndpoint ι L z k)) *
        latticeSum L κ G t (liftEndpoint ι L z k) y ∂cellLaw ι L :=
      lintegral_cover_tiling ι L _ hrow
    _ = ∑' k : ι → ℤ, ∫⁻ z, coverKilledMass κ (coverDomain L G) s x (liftEndpoint ι L z k) *
        W (periodicProject ι L z) * latticeSum L κ G t z y ∂cellLaw ι L := by
      simp_rw [latticeSum_left_shift, project_lift]
    _ = ∫⁻ z, ∑' k : ι → ℤ, coverKilledMass κ (coverDomain L G) s x (liftEndpoint ι L z k) *
        W (periodicProject ι L z) * latticeSum L κ G t z y ∂cellLaw ι L :=
      (lintegral_tsum fun k => (hcellterm k).aemeasurable).symm
    _ = _ := by simp only [latticeSum, ENNReal.tsum_mul_right]

end SFLean.Full.W.UFK22O
