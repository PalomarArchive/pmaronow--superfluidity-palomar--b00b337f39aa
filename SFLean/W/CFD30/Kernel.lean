module

public import SFLean.W.DEDUP16.Assembly
public import SFLean.W.RESID10.ColorKernel

@[expose] public section

noncomputable section

open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CFD30

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.DEDUP16 SFLean.Full.W.THW008 SFLean.Full.W.THW071

def colorRepresentative {g : Geometry} {J a b : ℕ}
    (σ : State g J) (m : Masks) (j : Fin (J+1)) (w : ℝ) (_hw : 0 < w)
    (F : Config a × Config b → Config J) (z : ℕ × Config b) (X : Config a) : ℂ :=
  (Real.sqrt ((Nat.choose J j.val : ℝ) / w) : ℂ) *
    (sectorFactor m j.val (F (X,z.2)) : ℂ) *
      (Real.sqrt (σ.weight z.1) : ℂ) * (σ.vector z.1).1 (F (X,z.2))

theorem colorRepresentative_measurable {g : Geometry} {J a b : ℕ} {O : Set Point}
    {m : Masks} (σ : State g J) (hm : masksValid g O m) (j : Fin (J+1))
    (w : ℝ) (hw : 0 < w)
    {F : Config a × Config b → Config J} (hF : Measurable F) :
    StronglyMeasurable (Function.uncurry (colorRepresentative σ m j w hw F)) := by
  have hcoord : Measurable (fun zX : (ℕ × Config b) × Config a =>
      F (zX.2,zX.1.2)) :=
    hF.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hn : Measurable (fun zX : (ℕ × Config b) × Config a => zX.1.1) :=
    measurable_fst.comp measurable_fst
  have hs : Measurable (fun nX : ℕ × Config J => (σ.vector nX.1).1 nX.2) :=
    (SFLean.Full.W.THX006.stronglyMeasurable_countable_family
      (fun n => Lp.stronglyMeasurable (σ.vector n).1)).measurable
  apply Measurable.stronglyMeasurable
  exact (((measurable_const.mul
    ((Complex.continuous_ofReal.comp
      (SFLean.Full.W.THW072.sectorFactor_continuous hm j.val)).measurable.comp hcoord)).mul
    ((measurable_of_countable
      (f := fun n : ℕ => (Real.sqrt (σ.weight n) : ℂ))).comp hn)).mul
        (hs.comp (hn.prodMk hcoord)))

theorem colorRepresentative_gram {g : Geometry} {J a b : ℕ} (σ : State g J)
    (hw : ∀ n, 0 ≤ σ.weight n) (m : Masks) (j : Fin (J+1)) {w : ℝ} (hwpos : 0 < w)
    (F : Config a × Config b → Config J) (X Y : Config a) (Z : Config b) :
    (∑' n, colorRepresentative σ m j w hwpos F (n,Z) X *
      star (colorRepresentative σ m j w hwpos F (n,Z) Y)) =
        sectorKernel σ m j.val (F (X,Z)) (F (Y,Z)) / (w : ℂ) := by
  let c : ℂ := Real.sqrt ((Nat.choose J j.val : ℝ) / w)
  have hc : c ^ 2 = (Nat.choose J j.val : ℂ) / (w : ℂ) := by
    dsimp only [c]
    norm_cast
    exact Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) hwpos.le)
  have hs (n : ℕ) : (Real.sqrt (σ.weight n) : ℂ) ^ 2 = (σ.weight n : ℂ) := by
    exact_mod_cast Real.sq_sqrt (hw n)
  calc
    _ = (c ^ 2 * (sectorFactor m j.val (F (X,Z)) : ℂ)) *
        stateKernel σ (F (X,Z)) (F (Y,Z)) *
          (sectorFactor m j.val (F (Y,Z)) : ℂ) := by
      rw [stateKernel, ← tsum_mul_left, ← tsum_mul_right]
      apply tsum_congr
      intro n
      dsimp only [colorRepresentative, c]
      simp only [map_mul, Complex.star_def, Complex.conj_ofReal]
      calc
        _ = (Real.sqrt ((Nat.choose J j.val : ℝ) / w) : ℂ) ^ 2 *
          (sectorFactor m j.val (F (X,Z)) : ℂ) *
          ((Real.sqrt (σ.weight n) : ℂ) ^ 2 * (σ.vector n).1 (F (X,Z)) *
            star ((σ.vector n).1 (F (Y,Z)))) *
          (sectorFactor m j.val (F (Y,Z)) : ℂ) := by
            simp only [Complex.star_def]
            ring
        _ = _ := by rw [hs n]; rfl
    _ = _ := by
      rw [hc]
      dsimp only [sectorKernel]
      ring

theorem coordinateSlice_coe {g : Geometry} {J a b : ℕ}
    {F : Config a × Config b → Config J}
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (u : Scalar g J) :
    ∀ᵐ Z ∂configLaw g b, coordinateSlice F u Z =ᵐ[configLaw g a]
      fun X => u (F (X,Z)) := by
  let := configLaw_sigmaFinite g a
  let := configLaw_sigmaFinite g b
  filter_upwards [sliceL2_memLp_ae (configLaw g a) (configLaw g b)
    ((Lp.stronglyMeasurable u).comp_measurable hF.measurable)
    ((Lp.memLp u).comp_measurePreserving hF)] with Z hZ
  exact sliceL2_coe (configLaw g a) hZ

theorem colorSliceEnsemble_scalar {g : Geometry} {J a b : ℕ} {O : Set Point}
    {m : Masks} (hm : masksValid g O m) (σ : State g J) (j : Fin (J+1))
    (w : ℝ) (hw : 0 < w)
    {F : Config a × Config b → Config J}
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (ι : Fin a → Fin J) :
    ∀ᵐ z ∂Measure.count.prod (configLaw g b),
      (colorSliceEnsemble hm σ j w F ι z).1 =ᵐ[configLaw g a]
        colorRepresentative σ m j w hw F z := by
  let := configLaw_sigmaFinite g a
  let := configLaw_sigmaFinite g b
  let c : ℂ := Real.sqrt ((Nat.choose J j.val : ℝ) / w)
  let C := SFLean.Full.W.AFD27.colorJet hm (firstLabels J j.val)
  have hrep (n : ℕ) : ∀ᵐ Z ∂configLaw g b,
      (colorSliceEnsemble hm σ j w F ι (n,Z)).1 =ᵐ[configLaw g a]
        colorRepresentative σ m j w hw F (n,Z) := by
    have hc := hF.quasiMeasurePreserving.ae
      (colorMultiplier_coe hm (firstLabels J j.val) (σ.vector n).1)
    have hc' := Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := configLaw g b)
        (ν := configLaw g a)).quasiMeasurePreserving.ae hc)
    filter_upwards [coordinateSlice_coe hF (C (σ.vector n)).1, hc'] with Z hZ hC
    let s := coordinateSlice F (C (σ.vector n)).1 Z
    let d : ℂ := Real.sqrt (σ.weight n)
    filter_upwards [hZ, hC, Lp.coeFn_smul c (d • s), Lp.coeFn_smul d s]
      with X hX hCX hcX hdX
    change (c • d • s) X = _
    rw [hcX, Pi.smul_apply, smul_eq_mul, hdX, Pi.smul_apply, smul_eq_mul]
    change (coordinateSlice F (C (σ.vector n)).1 Z) X = _ at hX
    rw [hX]
    change (C (σ.vector n)).1 (F (X,Z)) = _ at hCX
    rw [hCX, colorFactor_firstLabels]
    dsimp only [colorRepresentative, c, d]
    simp only [Prod.swap_prod_mk]
    ring
  have hall := ae_all_iff.mpr hrep
  exact (Measure.quasiMeasurePreserving_snd.ae hall).mono (fun z hz => hz z.1)

theorem colorSlice_covariance {g : Geometry} {J a b : ℕ} {O : Set Point}
    {m : Masks} (hm : masksValid g O m) {σ : State g J} (hσ : spectralStateValid σ)
    (hk : finiteKinetic σ) (j : Fin (J+1)) {w : ℝ} (hw : 0 < w)
    {F : Config a × Config b → Config J}
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (ι : Fin a → Fin J) {ρ : State g a} (hρ : spectralStateValid ρ)
    (hK : ∀ᵐ X ∂configLaw g a, ∀ᵐ Y ∂configLaw g a,
      Integrable (fun Z => sectorKernel σ m j.val (F (X,Z)) (F (Y,Z)))
        (configLaw g b) ∧
      stateKernel ρ X Y = (∫ Z, sectorKernel σ m j.val (F (X,Z)) (F (Y,Z))
        ∂configLaw g b) / (w : ℂ)) :
    SFLean.Full.W.THX006.covariance (Measure.count.prod (configLaw g b))
      (fun z => (colorSliceEnsemble hm σ j w F ι z).1) =
        SFLean.Full.W.THX002.stateOperator ρ := by
  let := configLaw_sigmaFinite g a
  let := configLaw_sigmaFinite g b
  have hv := colorSliceEnsemble_memLp hm hσ hk j w hF ι
  have hrep := colorSliceEnsemble_scalar hm σ j w hw hF ι
  have hmeas := colorRepresentative_measurable σ hm j w hw hF.measurable
  have hint := SFLean.Full.W.RESID10.representative_kernel_integrable hv.fst hmeas hrep
  apply SFLean.Full.W.RESID10.covariance_eq_stateOperator_of_kernel hv.fst hmeas hrep hρ
  filter_upwards [hK, hint] with X hX hiX
  filter_upwards [hX, hiX] with Y hY hiY
  rw [SFLean.Full.W.RESID10.integral_count_kernel hiY]
  simp_rw [colorRepresentative_gram σ hσ.1 m j hw F X Y]
  rw [integral_div]
  exact hY.2

theorem ColorSlicePairingStatement_holds :
    SFLean.Full.Contrib.DEDUP16.ColorSlicePairingStatement := by
  intro g J a b O m hm σ hσ hk j w hw F hF ι ρ hρ hK u v
  let := configLaw_sigmaFinite g b
  have hc := colorSlice_covariance hm hσ hk j hw hF ι hρ hK
  have hv := colorSliceEnsemble_memLp hm hσ hk j w hF ι
  rw [← SFLean.Full.W.THX002.stateOperator_pair hρ, ← hc,
    SFLean.Full.W.THX006.covariance_pair hv.fst.aestronglyMeasurable
      ((memLp_two_iff_integrable_sq_norm hv.fst.aestronglyMeasurable).mp hv.fst)]

end SFLean.Full.W.CFD30
