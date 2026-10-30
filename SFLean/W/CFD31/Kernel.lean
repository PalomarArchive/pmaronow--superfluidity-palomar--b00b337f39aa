module

public import SFLean.W.CFD31.Ensemble
public import SFLean.W.RESID10.RepresentativeKernel

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CFD31
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.DEDUP16 SFLean.Full.W.THW071

def sectorRepresentative {g : Geometry} {J a b : ℕ} (σ : State g J)
    (m : Masks) (j : Fin (J+1)) (F : Config a × Config b → Config J)
    (z : ℕ × Config b) (X : Config a) : ℂ :=
  (Real.sqrt (Nat.choose J j.val : ℝ) : ℂ) *
    (sectorFactor m j.val (F (X,z.2)) : ℂ) *
      (Real.sqrt (σ.weight z.1) : ℂ) * (σ.vector z.1).1 (F (X,z.2))

theorem sectorRepresentative_measurable {g : Geometry} {J a b : ℕ}
    {O : Set Point} {m : Masks} (hm : masksValid g O m) (σ : State g J)
    (j : Fin (J+1)) {F : Config a × Config b → Config J} (hF : Measurable F) :
    StronglyMeasurable (Function.uncurry (sectorRepresentative σ m j F)) := by
  have hf : Measurable (fun zX : (ℕ × Config b) × Config a => F (zX.2,zX.1.2)) :=
    hF.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hn : Measurable (fun zX : (ℕ × Config b) × Config a => zX.1.1) :=
    measurable_fst.comp measurable_fst
  have hs : Measurable (fun nX : ℕ × Config J => (σ.vector nX.1).1 nX.2) :=
    (THX006.stronglyMeasurable_countable_family
      (fun n => Lp.stronglyMeasurable (σ.vector n).1)).measurable
  exact (((measurable_const.mul
    ((THW072.sectorFactor_continuous hm j.val).measurable.complex_ofReal.comp hf)).mul
      ((measurable_of_countable (f := fun n : ℕ => (Real.sqrt (σ.weight n) : ℂ))).comp hn)).mul
        (hs.comp (hn.prodMk hf))).stronglyMeasurable

theorem sectorRepresentative_gram {g : Geometry} {J a b : ℕ}
    (σ : State g J) (hw : ∀ n, 0 ≤ σ.weight n) (m : Masks) (j : Fin (J+1))
    (F : Config a × Config b → Config J) (X Y : Config a) (Z : Config b) :
    (∑' n, sectorRepresentative σ m j F (n,Z) X *
      star (sectorRepresentative σ m j F (n,Z) Y)) =
        sectorKernel σ m j.val (F (X,Z)) (F (Y,Z)) := by
  have ha : (Real.sqrt (Nat.choose J j.val : ℝ) : ℂ) ^ 2 = (Nat.choose J j.val : ℂ) := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ (Nat.choose J j.val : ℝ) from Nat.cast_nonneg _)
  have hs (n : ℕ) : (Real.sqrt (σ.weight n) : ℂ) ^ 2 = (σ.weight n : ℂ) := by
    exact_mod_cast Real.sq_sqrt (hw n)
  rw [sectorKernel, stateKernel, ← tsum_mul_left, ← tsum_mul_right]
  apply tsum_congr
  intro n
  simp only [sectorRepresentative, map_mul, Complex.star_def, Complex.conj_ofReal]
  calc
    _ = (Real.sqrt (Nat.choose J j.val : ℝ) : ℂ) ^ 2 *
      (sectorFactor m j.val (F (X,Z)) : ℂ) *
        ((Real.sqrt (σ.weight n) : ℂ) ^ 2 * (σ.vector n).1 (F (X,Z)) *
          star ((σ.vector n).1 (F (Y,Z)))) *
            (sectorFactor m j.val (F (Y,Z)) : ℂ) := by
              simp only [Complex.star_def]
              ring
    _ = _ := by rw [ha, hs]; rfl

theorem coordinateSlice_coe {g : Geometry} {J a b : ℕ}
    {F : Config a × Config b → Config J}
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (u : Scalar g J) : ∀ᵐ Z ∂configLaw g b,
      coordinateSlice F u Z =ᵐ[configLaw g a] fun X => u (F (X,Z)) := by
  let := THW008.configLaw_sigmaFinite g a
  let := THW008.configLaw_sigmaFinite g b
  filter_upwards [THW008.sliceL2_memLp_ae (configLaw g a) (configLaw g b)
    ((Lp.stronglyMeasurable u).comp_measurable hF.measurable)
    ((Lp.memLp u).comp_measurePreserving hF)] with Z hZ
  exact THW008.sliceL2_coe (configLaw g a) hZ

theorem sectorSlice_represents {g : Geometry} {J a b : ℕ} {O : Set Point}
    {m : Masks} (hm : masksValid g O m) (σ : State g J) (j : Fin (J+1))
    {F : Config a × Config b → Config J}
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (ι : Fin a → Fin J) : ∀ᵐ z ∂Measure.count.prod (configLaw g b),
      (sectorSlice hm σ j F ι z).1 =ᵐ[configLaw g a] sectorRepresentative σ m j F z := by
  let := THW008.configLaw_sigmaFinite g a
  let := THW008.configLaw_sigmaFinite g b
  have heach (n : ℕ) : ∀ᵐ Z ∂configLaw g b,
      (sectorSlice hm σ j F ι (n,Z)).1 =ᵐ[configLaw g a]
        sectorRepresentative σ m j F (n,Z) := by
    have hmul := Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
        (hF.quasiMeasurePreserving.ae
          (colorMultiplier_coe hm (firstLabels J j.val) (σ.vector n).1)))
    filter_upwards [coordinateSlice_coe hF
      (colorMultiplier hm (firstLabels J j.val) (σ.vector n).1), hmul] with Z hZ hmZ
    rw [sectorSlice_eq]
    let s := coordinateSlice F
      (colorMultiplier hm (firstLabels J j.val) (σ.vector n).1) Z
    filter_upwards [hZ, hmZ,
      Lp.coeFn_smul (Real.sqrt (σ.weight n) : ℂ) s,
      Lp.coeFn_smul (Real.sqrt (Nat.choose J j.val : ℝ) : ℂ)
        ((Real.sqrt (σ.weight n) : ℂ) • s)] with X hX hmX h1 h2
    change ((Real.sqrt (Nat.choose J j.val : ℝ) : ℂ) •
      (Real.sqrt (σ.weight n) : ℂ) • s) X = _
    rw [h2, Pi.smul_apply, smul_eq_mul, h1, Pi.smul_apply, smul_eq_mul]
    change s X = _ at hX
    have hmX' := hmX
    change (colorMultiplier hm (firstLabels J j.val) (σ.vector n).1) (F (X,Z)) =
      (colorFactor m (firstLabels J j.val) (F (X,Z)) : ℂ) *
        (σ.vector n).1 (F (X,Z)) at hmX'
    rw [hX, hmX', colorFactor_firstLabels]
    unfold sectorRepresentative
    ring
  exact (Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.mpr heach)).mono
    fun z hz => hz z.1

theorem sectorSlice_pair {g : Geometry} {J a b : ℕ} {O : Set Point}
    {m : Masks} (hm : masksValid g O m) {σ : State g J}
    (hσ : spectralStateValid σ) (hk : finiteKinetic σ) (j : Fin (J+1))
    {F : Config a × Config b → Config J}
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (ι : Fin a → Fin J) {τ : State g a} (hτ : spectralStateValid τ)
    {w : ℝ} (hw : 0 < w)
    (hrel : ∀ᵐ X ∂configLaw g a, ∀ᵐ Y ∂configLaw g a,
      Integrable (fun Z => sectorKernel σ m j.val (F (X,Z)) (F (Y,Z))) (configLaw g b) ∧
      stateKernel τ X Y = (∫ Z, sectorKernel σ m j.val (F (X,Z)) (F (Y,Z))
        ∂configLaw g b) / (w : ℂ)) (u t : Scalar g a) :
    (∫ z, inner ℂ u (sectorSlice hm σ j F ι z).1 *
      inner ℂ (sectorSlice hm σ j F ι z).1 t
        ∂Measure.count.prod (configLaw g b)) = (w : ℂ) * statePair τ u t := by
  let := THW008.configLaw_sigmaFinite g a
  let := THW008.configLaw_sigmaFinite g b
  have hv := sectorSlice_memLp hm hσ hk j hF ι
  have hmR := sectorRepresentative_measurable hm σ j hF.measurable
  have hrep := sectorSlice_represents hm σ j hF ι
  have hi := RESID10.representative_kernel_integrable hv.fst hmR hrep
  have hK : ∀ᵐ X ∂configLaw g a, ∀ᵐ Y ∂configLaw g a,
      (∫ z, sectorRepresentative σ m j F z X * star (sectorRepresentative σ m j F z Y)
        ∂Measure.count.prod (configLaw g b)) = (w : ℂ) * stateKernel τ X Y := by
    filter_upwards [hrel, hi] with X hX hiX
    filter_upwards [hX, hiX] with Y hY hiY
    rw [RESID10.integral_count_kernel hiY]
    simp_rw [sectorRepresentative_gram σ hσ.1]
    rw [hY.2]
    have hwc : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
    field_simp [hwc]
  have hprod := (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun (RESID10.representative_kernel_measurable _ hmR).measurable
      ((THX002.stateKernel_measurable τ).const_mul (w : ℂ)))).mpr hK
  rw [← THX006.covariance_pair hv.fst.aestronglyMeasurable
      ((memLp_two_iff_integrable_sq_norm hv.fst.aestronglyMeasurable).mp hv.fst),
    RESID10.covariance_pair_representative hv.fst hmR hrep,
    THX002.statePair_kernel_integral hτ, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hprod] with XY hXY
  rw [hXY]
  ring

end SFLean.Full.W.CFD31
