module

public import SFLean.W.THX006.JetReconstruction
public import SFLean.W.AFD27.MixedIMS

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID12
open SFLean.Full.Thermal.Energy

def coordinateScalar {g : Geometry} {J a b : ℕ}
    (F : Config a × Config b → Config J) (u : Scalar g J) (Y : Config b) :
    Scalar g a :=
  let := THW008.configLaw_sigmaFinite g a
  THW008.sliceL2 (configLaw g a) (fun Z => u (F Z)) Y

def coordinateJet {g : Geometry} {J a b : ℕ}
    (F : Config a × Config b → Config J) (d : Direction a → Direction J)
    (u : Jet g J) (Y : Config b) : Jet g a :=
  (coordinateScalar F u.1 Y, fun p => coordinateScalar F (u.2 (d p)) Y)

def coordinateEnsemble {g : Geometry} {J a b : ℕ}
    (F : Config a × Config b → Config J) (d : Direction a → Direction J)
    (w : ℕ → ℝ) (v : ℕ → Jet g J) (z : ℕ × Config b) : Jet g a :=
  (Real.sqrt (w z.1) : ℂ) • coordinateJet F d (v z.1) z.2

variable {g : Geometry} {J a b : ℕ}
  {F : Config a × Config b → Config J}

theorem coordinateScalar_measurable
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (u : Scalar g J) : StronglyMeasurable (coordinateScalar F u) := by
  let := THW008.configLaw_sigmaFinite g a
  exact THW008.sliceL2_stronglyMeasurable _
    ((Lp.stronglyMeasurable u).comp_measurable hF.measurable)

theorem coordinateScalar_coe
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (u : Scalar g J) : ∀ᵐ Y ∂configLaw g b, ∀ᵐ X ∂configLaw g a,
      coordinateScalar F u Y X = u (F (X,Y)) := by
  let := THW008.configLaw_sigmaFinite g a
  let := THW008.configLaw_sigmaFinite g b
  filter_upwards [THW008.sliceL2_memLp_ae _ _
    ((Lp.stronglyMeasurable u).comp_measurable hF.measurable)
    ((Lp.memLp u).comp_measurePreserving hF)] with Y hY
  exact THW008.sliceL2_coe _ hY

theorem coordinateScalar_integrable
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (u : Scalar g J) :
    Integrable (fun Y => ‖coordinateScalar F u Y‖ ^ 2) (configLaw g b) := by
  let := THW008.configLaw_sigmaFinite g a
  let := THW008.configLaw_sigmaFinite g b
  exact THW008.sliceL2_integrable_norm_sq _ _
    ((Lp.stronglyMeasurable u).comp_measurable hF.measurable)
    ((Lp.memLp u).comp_measurePreserving hF)

theorem coordinateScalar_integral
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (he : MeasurableEmbedding F) (u : Scalar g J) :
    (∫ Y, ‖coordinateScalar F u Y‖ ^ 2 ∂configLaw g b) = ‖u‖ ^ 2 := by
  let := THW008.configLaw_sigmaFinite g a
  let := THW008.configLaw_sigmaFinite g b
  change (∫ Y, ‖THW008.sliceL2 (configLaw g a) (fun Z => u (F Z)) Y‖ ^ 2
    ∂configLaw g b) = _
  calc
    _ = ∫ Z, ‖u (F Z)‖ ^ 2 ∂(configLaw g a).prod (configLaw g b) :=
      THW008.sliceL2_integral_norm_sq _ _
        ((Lp.stronglyMeasurable u).comp_measurable hF.measurable)
        ((Lp.memLp u).comp_measurePreserving hF)
    _ = ∫ X, ‖u X‖ ^ 2 ∂configLaw g J := hF.integral_comp he (fun X => ‖u X‖ ^ 2)
    _ = _ := (OAI.IndicatorStrong.norm_sq_integral u).symm

theorem coordinateJet_measurable
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (d : Direction a → Direction J) (u : Jet g J) :
    StronglyMeasurable (coordinateJet F d u) := by
  let := THW008.configLaw_sigmaFinite g a
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have : SecondCountableTopology ↥(Scalar g a) := inferInstance
  borelize ↥(Scalar g a)
  apply (coordinateScalar_measurable hF u.1).prodMk
  apply Measurable.stronglyMeasurable
  exact measurable_pi_iff.mpr (fun p => (coordinateScalar_measurable hF (u.2 (d p))).measurable)

theorem coordinateJet_integrable
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (d : Direction a → Direction J) (u : Jet g J) :
    Integrable (fun Y => kinetic (coordinateJet F d u Y)) (configLaw g b) :=
  integrable_finsetSum _ (fun p _ => coordinateScalar_integrable hF (u.2 (d p)))

theorem coordinateJet_integral
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (he : MeasurableEmbedding F) (d : Direction a → Direction J) (u : Jet g J) :
    (∫ Y, kinetic (coordinateJet F d u Y) ∂configLaw g b) =
      ∑ p : Direction a, ‖u.2 (d p)‖ ^ 2 := by
  rw [show (fun Y => kinetic (coordinateJet F d u Y)) =
    (fun Y => ∑ p : Direction a, ‖coordinateScalar F (u.2 (d p)) Y‖ ^ 2) from rfl]
  rw [integral_finsetSum _ (fun p _ => coordinateScalar_integrable hF (u.2 (d p)))]
  exact Finset.sum_congr rfl (fun p _ => coordinateScalar_integral hF he (u.2 (d p)))

theorem coordinateEnsemble_measurable
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (d : Direction a → Direction J) (w : ℕ → ℝ) (v : ℕ → Jet g J) :
    StronglyMeasurable (coordinateEnsemble F d w v) :=
  THX006.stronglyMeasurable_countable_family (fun n =>
    (coordinateJet_measurable hF d (v n)).const_smul (Real.sqrt (w n) : ℂ))

theorem coordinateEnsemble_scalar_sq
    (d : Direction a → Direction J) (w : ℕ → ℝ) (v : ℕ → Jet g J)
    (hw : ∀ n, 0 ≤ w n) (z : ℕ × Config b) :
    ‖(coordinateEnsemble F d w v z).1‖ ^ 2 =
      w z.1 * ‖coordinateScalar F (v z.1).1 z.2‖ ^ 2 := by
  change ‖(Real.sqrt (w z.1) : ℂ) • coordinateScalar F (v z.1).1 z.2‖ ^ 2 = _
  rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (hw z.1)]

theorem coordinateEnsemble_kinetic
    (d : Direction a → Direction J) (w : ℕ → ℝ) (v : ℕ → Jet g J)
    (hw : ∀ n, 0 ≤ w n) (z : ℕ × Config b) :
    kinetic (coordinateEnsemble F d w v z) =
      w z.1 * kinetic (coordinateJet F d (v z.1) z.2) := by
  rw [coordinateEnsemble, THX006.kinetic_smul, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt (hw z.1)]

theorem coordinateEnsemble_scalar_integrable
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (he : MeasurableEmbedding F) (d : Direction a → Direction J)
    (w : ℕ → ℝ) (v : ℕ → Jet g J) (hw : ∀ n, 0 ≤ w n)
    (hs : Summable (fun n => w n * ‖(v n).1‖ ^ 2)) :
    Integrable (fun z => ‖(coordinateEnsemble F d w v z).1‖ ^ 2)
      (Measure.count.prod (configLaw g b)) := by
  let := THW008.configLaw_sigmaFinite g b
  simp_rw [coordinateEnsemble_scalar_sq d w v hw]
  apply THX006.integrable_count_prod
    (v := fun n Y => w n * ‖coordinateScalar F (v n).1 Y‖ ^ 2)
  · intro n
    exact ((coordinateScalar_measurable hF (v n).1).norm.pow 2).const_mul _
  · intro n
    exact (coordinateScalar_integrable hF (v n).1).const_mul _
  · simpa only [Real.norm_of_nonneg (mul_nonneg (hw _) (sq_nonneg _)),
      integral_const_mul, coordinateScalar_integral hF he] using hs

theorem coordinateEnsemble_scalar_integral
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (he : MeasurableEmbedding F) (d : Direction a → Direction J)
    (w : ℕ → ℝ) (v : ℕ → Jet g J) (hw : ∀ n, 0 ≤ w n)
    (hs : Summable (fun n => w n * ‖(v n).1‖ ^ 2)) :
    (∫ z, ‖(coordinateEnsemble F d w v z).1‖ ^ 2
      ∂Measure.count.prod (configLaw g b)) = ∑' n, w n * ‖(v n).1‖ ^ 2 := by
  let := THW008.configLaw_sigmaFinite g b
  rw [THX006.integral_count_prod (coordinateEnsemble_scalar_integrable hF he d w v hw hs)]
  simp_rw [coordinateEnsemble_scalar_sq d w v hw, integral_const_mul,
    coordinateScalar_integral hF he]

theorem coordinateEnsemble_kinetic_integrable
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (he : MeasurableEmbedding F) (d : Direction a → Direction J)
    (w : ℕ → ℝ) (v : ℕ → Jet g J) (hw : ∀ n, 0 ≤ w n)
    (hs : Summable (fun n => w n * ∑ p : Direction a, ‖(v n).2 (d p)‖ ^ 2)) :
    Integrable (fun z => kinetic (coordinateEnsemble F d w v z))
      (Measure.count.prod (configLaw g b)) := by
  let := THW008.configLaw_sigmaFinite g b
  simp_rw [coordinateEnsemble_kinetic d w v hw]
  apply THX006.integrable_count_prod
    (v := fun n Y => w n * kinetic (coordinateJet F d (v n) Y))
  · intro n
    have hc : Continuous (kinetic (g := g) (j := a)) := by unfold kinetic; fun_prop
    exact (hc.comp_stronglyMeasurable (coordinateJet_measurable hF d (v n))).const_mul _
  · intro n
    exact (coordinateJet_integrable hF d (v n)).const_mul _
  · simpa only [Real.norm_of_nonneg (mul_nonneg (hw _) (kinetic_nonneg _)),
      integral_const_mul, coordinateJet_integral hF he] using hs

theorem coordinateEnsemble_kinetic_integral
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (he : MeasurableEmbedding F) (d : Direction a → Direction J)
    (w : ℕ → ℝ) (v : ℕ → Jet g J) (hw : ∀ n, 0 ≤ w n)
    (hs : Summable (fun n => w n * ∑ p : Direction a, ‖(v n).2 (d p)‖ ^ 2)) :
    (∫ z, kinetic (coordinateEnsemble F d w v z)
      ∂Measure.count.prod (configLaw g b)) =
        ∑' n, w n * ∑ p : Direction a, ‖(v n).2 (d p)‖ ^ 2 := by
  let := THW008.configLaw_sigmaFinite g b
  rw [THX006.integral_count_prod (coordinateEnsemble_kinetic_integrable hF he d w v hw hs)]
  simp_rw [coordinateEnsemble_kinetic d w v hw, integral_const_mul,
    coordinateJet_integral hF he]

theorem coordinateEnsemble_memLp
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (he : MeasurableEmbedding F) (d : Direction a → Direction J)
    (w : ℕ → ℝ) (v : ℕ → Jet g J) (hw : ∀ n, 0 ≤ w n)
    (hs : Summable (fun n => w n * ‖(v n).1‖ ^ 2))
    (hk : Summable (fun n => w n * ∑ p : Direction a, ‖(v n).2 (d p)‖ ^ 2)) :
    MemLp (coordinateEnsemble F d w v) 2 (Measure.count.prod (configLaw g b)) :=
  THX006.jet_memLp (coordinateEnsemble_measurable hF d w v).aestronglyMeasurable
    (coordinateEnsemble_scalar_integrable hF he d w v hw hs)
    (coordinateEnsemble_kinetic_integrable hF he d w v hw hk)

theorem coordinateEnsemble_mem_form
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (d : Direction a → Direction J) (w : ℕ → ℝ) (v : ℕ → Jet g J)
    (hw : ∀ n, 0 ≤ w n) (r : ℝ)
    (hform : ∀ n, 0 < w n → ∀ᵐ Y ∂configLaw g b,
      coordinateJet F d (v n) Y ∈ formDomain g r a univ true) :
    ∀ᵐ z ∂Measure.count.prod (configLaw g b),
      coordinateEnsemble F d w v z ∈ formDomain g r a univ true := by
  let := THW008.configLaw_sigmaFinite g b
  borelize (Jet g a)
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr
  · apply Measure.ae_count_iff.mpr
    intro n
    by_cases hn : 0 < w n
    · filter_upwards [hform n hn] with Y hY
      exact (THW019.formSubmodule g r a univ true).smul_mem _ hY
    · have hz : w n = 0 := le_antisymm (le_of_not_gt hn) (hw n)
      filter_upwards [] with Y
      simp only [coordinateEnsemble, hz, Real.sqrt_zero, Complex.ofReal_zero, zero_smul]
      exact subset_closure (THW019.smoothCore_zero g r a univ true)
  · exact (formDomain_closed g r a univ true).measurableSet.preimage
      (coordinateEnsemble_measurable hF d w v).measurable

end SFLean.Full.W.RESID12
