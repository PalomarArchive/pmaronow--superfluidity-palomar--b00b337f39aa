module

public import SFLean.W.RESID12.KernelPair

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID12
open SFLean.Full.Thermal.Energy

def coordinateWave {g : Geometry} {J a b : ℕ}
    (F : Config a × Config b → Config J) (w : ℕ → ℝ) (v : ℕ → Jet g J)
    (Z : (ℕ × Config b) × Config a) : ℂ :=
  (Real.sqrt (w Z.1.1) : ℂ) * (v Z.1.1).1 (F (Z.2,Z.1.2))

variable {g : Geometry} {J a b : ℕ} {F : Config a × Config b → Config J}

theorem coordinateWave_measurable
    (hF : Measurable F) (w : ℕ → ℝ) (v : ℕ → Jet g J) :
    StronglyMeasurable (coordinateWave F w v) := by
  have hm := THX006.stronglyMeasurable_countable_family (fun n =>
    ((Lp.stronglyMeasurable (v n).1).comp_measurable hF).const_mul (Real.sqrt (w n) : ℂ))
  exact hm.comp_measurable
    ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))

theorem coordinateWave_coe
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (d : Direction a → Direction J) (w : ℕ → ℝ) (v : ℕ → Jet g J) :
    ∀ᵐ z ∂Measure.count.prod (configLaw g b), ∀ᵐ X ∂configLaw g a,
      (coordinateEnsemble F d w v z).1 X = coordinateWave F w v (z,X) := by
  let := THW008.configLaw_sigmaFinite g b
  have hn (n : ℕ) : ∀ᵐ Y ∂configLaw g b, ∀ᵐ X ∂configLaw g a,
      (coordinateEnsemble F d w v (n,Y)).1 X = coordinateWave F w v ((n,Y),X) := by
    filter_upwards [coordinateScalar_coe hF (v n).1] with Y hY
    filter_upwards [hY, Lp.coeFn_smul (Real.sqrt (w n) : ℂ)
      (coordinateScalar F (v n).1 Y)] with X hX hmul
    change ((Real.sqrt (w n) : ℂ) • coordinateScalar F (v n).1 Y) X = _
    rw [hmul, Pi.smul_apply, smul_eq_mul, hX]
    rfl
  have hall := ae_all_iff.mpr hn
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hall] with z hz
  exact hz z.1

theorem coordinateWave_product
    (w : ℕ → ℝ) (v : ℕ → Jet g J) (hw : ∀ n, 0 ≤ w n)
    (X Y : Config a) (z : ℕ × Config b) :
    coordinateWave F w v (z,X) * star (coordinateWave F w v (z,Y)) =
      (w z.1 : ℂ) * (v z.1).1 (F (X,z.2)) * star ((v z.1).1 (F (Y,z.2))) := by
  simp only [coordinateWave, star_mul, Complex.star_def, Complex.conj_ofReal]
  have he : (Real.sqrt (w z.1) : ℂ) * (Real.sqrt (w z.1) : ℂ) = (w z.1 : ℂ) := by
    norm_cast
    exact Real.mul_self_sqrt (hw z.1)
  calc
    _ = ((Real.sqrt (w z.1) : ℂ) * (Real.sqrt (w z.1) : ℂ)) *
        (v z.1).1 (F (X,z.2)) * star ((v z.1).1 (F (Y,z.2))) := by
      simp only [Complex.star_def]
      ring
    _ = _ := by simp only [he, starRingEnd_apply]

theorem coordinateEnsemble_scalar_memLp
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (he : MeasurableEmbedding F) (d : Direction a → Direction J)
    (w : ℕ → ℝ) (v : ℕ → Jet g J) (hw : ∀ n, 0 ≤ w n)
    (hs : Summable (fun n => w n * ‖(v n).1‖ ^ 2)) :
    MemLp (fun z => (coordinateEnsemble F d w v z).1) 2
      (Measure.count.prod (configLaw g b)) :=
  (memLp_two_iff_integrable_sq_norm
    (continuous_fst.comp_stronglyMeasurable
      (coordinateEnsemble_measurable hF d w v)).aestronglyMeasurable).mpr
    (coordinateEnsemble_scalar_integrable hF he d w v hw hs)

theorem coordinateEnsemble_kernel_pair
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (he : MeasurableEmbedding F) (d : Direction a → Direction J)
    (w : ℕ → ℝ) (v : ℕ → Jet g J) (hw : ∀ n, 0 ≤ w n)
    (hs : Summable (fun n => w n * ‖(v n).1‖ ^ 2)) (f h : Scalar g a) :
    (∫ z, inner ℂ f (coordinateEnsemble F d w v z).1 *
      inner ℂ (coordinateEnsemble F d w v z).1 h
      ∂Measure.count.prod (configLaw g b)) =
      ∫ P : Config a × Config a, star (f P.1) *
        (∫ Z, ∑' n, (w n : ℂ) * (v n).1 (F (P.1,Z)) * star ((v n).1 (F (P.2,Z)))
          ∂configLaw g b) * h P.2 ∂(configLaw g a).prod (configLaw g a) := by
  let := THW008.configLaw_sigmaFinite g a
  let := THW008.configLaw_sigmaFinite g b
  have hU := coordinateEnsemble_scalar_memLp hF he d w v hw hs
  have hψ := coordinateWave_measurable hF.measurable w v
  have hcoe := coordinateWave_coe hF d w v
  rw [ensemble_kernel_pair hU hψ hcoe]
  have hprod : ∀ᵐ P ∂(configLaw g a).prod (configLaw g a),
      Integrable (fun z => coordinateWave F w v (z,P.1) *
        star (coordinateWave F w v (z,P.2))) (Measure.count.prod (configLaw g b)) := by
    have hsq := (ensemble_square_integrable hU hψ hcoe).prod_left_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hsq,
      Measure.quasiMeasurePreserving_snd.ae hsq] with P hX hY
    have hm (X : Config a) : AEStronglyMeasurable
        (fun z => coordinateWave F w v (z,X)) (Measure.count.prod (configLaw g b)) :=
      (hψ.comp_measurable measurable_prodMk_right).aestronglyMeasurable
    exact ((memLp_two_iff_integrable_sq_norm (hm P.1)).mpr hX).integrable_mul
      ((memLp_two_iff_integrable_sq_norm (hm P.2)).mpr hY).star
  apply integral_congr_ae
  filter_upwards [hprod] with P hP
  congr 2
  rw [integral_prod_symm _ hP]
  apply integral_congr_ae
  filter_upwards [hP.prod_left_ae] with Z hZ
  rw [integral_countable hZ]
  simpa using tsum_congr (fun n => coordinateWave_product (F := F) w v hw P.1 P.2 (n,Z))

theorem coordinateKernel_measurable
    (hF : Measurable F) (w : ℕ → ℝ) (v : ℕ → Jet g J) :
    Measurable (fun P : Config a × Config a =>
      ∫ Z, ∑' n, (w n : ℂ) * (v n).1 (F (P.1,Z)) * star ((v n).1 (F (P.2,Z)))
        ∂configLaw g b) := by
  let := THW008.configLaw_sigmaFinite g b
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right'
    (f := fun Z : (Config a × Config a) × Config b =>
      ∑' n, (w n : ℂ) * (v n).1 (F (Z.1.1,Z.2)) * star ((v n).1 (F (Z.1.2,Z.2))))
  apply Measurable.stronglyMeasurable
  apply Measurable.tsum
  intro n
  exact (measurable_const.mul ((Lp.stronglyMeasurable (v n).1).measurable.comp
    (hF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))).mul
    (continuous_star.measurable.comp ((Lp.stronglyMeasurable (v n).1).measurable.comp
      (hF.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))

end SFLean.Full.W.RESID12
