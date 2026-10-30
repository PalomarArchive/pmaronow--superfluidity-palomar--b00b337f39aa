module

public import SFLean.W.RESID225.Field
public import SFLean.Full.Contrib.DEDUP16.SliceStatements

@[expose] public section

noncomputable section

open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID225

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.AFD3301 SFLean.Full.W.DEDUP16 SFLean.Full.W.THW071

def colorField {g : Geometry} {J a b : ℕ} (σ : State g J) (m : Masks)
    (j : Fin (J+1)) (w : ℝ) (F : Config a × Config b → Config J) :
    Config a × (ℕ × Config b) → ℂ :=
  coordinateField F (stateField σ ((Nat.choose J j.val : ℝ) / w)
    (colorFactor m (firstLabels J j.val)))

theorem colorField_measurable {g : Geometry} {J a b : ℕ} {O : Set Point}
    {m : Masks} (hm : masksValid g O m) (σ : State g J) (j : Fin (J+1)) (w : ℝ)
    {F : Config a × Config b → Config J} (hF : Measurable F) :
    StronglyMeasurable (colorField σ m j w F) :=
  coordinateField_measurable hF
    (stateField_measurable σ _ (colorFactor_continuous hm _).measurable)

theorem colorField_memLp {g : Geometry} {J a b : ℕ} {O : Set Point}
    {m : Masks} (hm : masksValid g O m) {σ : State g J} (hσ : spectralStateValid σ)
    (j : Fin (J+1)) {w : ℝ} (hw : 0 < w) {F : Config a × Config b → Config J}
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J)) :
    MemLp (colorField σ m j w F) 2
      ((configLaw g a).prod (Measure.count.prod (configLaw g b))) := by
  apply coordinateField_memLp hF
  apply stateField_memLp hσ (div_nonneg (Nat.cast_nonneg _) hw.le)
    (colorFactor_continuous hm _).measurable
  intro X
  exact (sq_le_one_iff_abs_le_one _).mpr (colorFactor_abs_le_one hm _ X)

set_option maxHeartbeats 800000 in
theorem colorField_slice_eq {g : Geometry} {J a b : ℕ} {O : Set Point}
    {m : Masks} (hm : masksValid g O m) {σ : State g J} (hσ : spectralStateValid σ)
    (j : Fin (J+1)) {w : ℝ} (hw : 0 < w) {F : Config a × Config b → Config J}
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (ι : Fin a → Fin J) :
    ∀ᵐ z ∂Measure.count.prod (configLaw g b),
      THW008.sliceL2 (configLaw g a) (colorField σ m j w F) z =
        (colorSliceEnsemble hm σ j w F ι z).1 := by
  have := THX002.configLaw_sigmaFinite g a
  have := THX002.configLaw_sigmaFinite g b
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  borelize ↥(Scalar g a)
  have hψ := colorField_measurable hm σ j w hF.measurable
  have hψ₂ := colorField_memLp hm hσ j hw hF
  have hs := THW008.sliceL2_memLp_ae (configLaw g a)
    (Measure.count.prod (configLaw g b)) hψ hψ₂
  have he : ∀ n : ℕ, ∀ᵐ Z ∂configLaw g b,
      (fun X => ((AFD27.colorJet hm (firstLabels J j.val) (σ.vector n)).1) (F (X,Z)))
        =ᵐ[configLaw g a] (fun X =>
          (colorFactor m (firstLabels J j.val) (F (X,Z)) : ℂ) * (σ.vector n).1 (F (X,Z))) := by
    intro n
    exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      (hF.quasiMeasurePreserving.ae_eq_comp
        (colorMultiplier_coe hm (firstLabels J j.val) (σ.vector n).1)))
  have hr : ∀ n : ℕ, ∀ᵐ Z ∂configLaw g b,
      MemLp (fun X => ((AFD27.colorJet hm (firstLabels J j.val) (σ.vector n)).1)
        (F (X,Z))) 2 (configLaw g a) := by
    intro n
    exact THW008.sliceL2_memLp_ae _ _
      ((Lp.stronglyMeasurable _).comp_measurable hF.measurable)
      ((Lp.memLp _).comp_measurePreserving hF)
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (THW008.sliceL2_stronglyMeasurable (configLaw g a) hψ).measurable
    (continuous_fst.comp_stronglyMeasurable
      (colorSliceEnsemble_stronglyMeasurable hm σ j w hF.measurable ι)).measurable)).mpr
  apply Measure.ae_count_iff.mpr
  intro n
  filter_upwards [(Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod hs)) n,
    he n, hr n] with Z hz heZ hrZ
  let z := (n,Z)
  have hc : 0 ≤ (Nat.choose J j.val : ℝ) / w :=
    div_nonneg (Nat.cast_nonneg _) hw.le
  apply Lp.ext
  have hleft := THW008.sliceL2_coe (configLaw g a) hz
  have hright := THW008.sliceL2_coe (configLaw g a)
    (f := fun W => ((AFD27.colorJet hm (firstLabels J j.val) (σ.vector n)).1) (F W))
    (y := Z) hrZ
  change (THW008.sliceL2 (configLaw g a) (colorField σ m j w F) z : Config a → ℂ)
    =ᵐ[configLaw g a] ((Real.sqrt ((Nat.choose J j.val : ℝ) / w) : ℂ) •
      (Real.sqrt (σ.weight z.1) : ℂ) •
        coordinateSlice F (AFD27.colorJet hm (firstLabels J j.val) (σ.vector z.1)).1 z.2 :
          Scalar g a)
  filter_upwards [hleft, hright, heZ,
    Lp.coeFn_smul (Real.sqrt ((Nat.choose J j.val : ℝ) / w) : ℂ)
      ((Real.sqrt (σ.weight z.1) : ℂ) •
        coordinateSlice F (AFD27.colorJet hm (firstLabels J j.val) (σ.vector z.1)).1 z.2),
    Lp.coeFn_smul (Real.sqrt (σ.weight z.1) : ℂ)
      (coordinateSlice F (AFD27.colorJet hm (firstLabels J j.val) (σ.vector z.1)).1 z.2)]
      with X hleftX hrightX hgoodX hsm₁ hsm₂
  rw [hleftX, hsm₁]
  change colorField σ m j w F (X,z) = _ * _
  rw [hsm₂]
  simp only [Pi.smul_apply, smul_eq_mul, coordinateSlice, z]
  rw [hrightX, hgoodX]
  simp only [colorField, coordinateField, stateField, Real.sqrt_mul hc,
    Complex.ofReal_mul]
  ring

end SFLean.Full.W.RESID225
