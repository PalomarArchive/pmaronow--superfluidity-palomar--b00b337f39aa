module

public import SFLean.W.AFD27.ColorJets

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD27
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.THW071

theorem maskCost_particle_bound {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : Config J,
      0 ≤ particleSum (maskCost m) X ∧ particleSum (maskCost m) X ≤ C := by
  obtain ⟨L, hi, ho⟩ := hm.1
  refine ⟨(J : ℝ) * (6 * (L : ℝ)^2), by positivity, fun X => ⟨?_, ?_⟩⟩
  · exact Finset.sum_nonneg (fun i _ => THW061.maskCost_nonneg m (X i))
  · calc
      particleSum (maskCost m) X ≤ ∑ _i : Fin J, 6 * (L : ℝ)^2 :=
        Finset.sum_le_sum (fun i _ => THW061.maskCost_le m L hi ho (X i))
      _ = _ := by simp

theorem maskCost_particle_measurable {J : ℕ} (m : Masks) :
    Measurable (particleSum (maskCost m) : Config J → ℝ) :=
  Finset.measurable_sum _ (fun i _ =>
    (THW061.maskCost_measurable m).comp (measurable_pi_apply i))

theorem maskCost_weight_integrable {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} (u : Scalar g J) :
    Integrable (fun X => particleSum (maskCost m) X * ‖u X‖^2) (configLaw g J) := by
  obtain ⟨C, _, hC⟩ := maskCost_particle_bound (J := J) hm
  apply ((Lp.memLp u).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).bdd_mul
    (maskCost_particle_measurable m).aestronglyMeasurable
  filter_upwards [] with X
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hC X).1] using (hC X).2

theorem masks_config_ae_differentiable {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) (J : ℕ) :
    ∀ᵐ X ∂configLaw g J, ∀ i,
      DifferentiableAt ℝ m.inside (X i) ∧ DifferentiableAt ℝ m.outside (X i) := by
  let := pointLaw_sigmaFinite g
  exact ae_all_iff.mpr (fun i =>
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin J => pointLaw g) (i := i)).eventually
      (THW061.masksValid_ae_differentiable g O m hm))

theorem color_scalar_direction_ims {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} (p : Direction J) (X : Config J)
    (hi : DifferentiableAt ℝ m.inside (X p.1))
    (ho : DifferentiableAt ℝ m.outside (X p.1)) (u v : ℂ) :
    (∑ s : Finset (Fin J),
      ‖(colorFactor m s X : ℂ) * v + (colorDerivative m s p X : ℂ) * u‖^2) =
      ‖v‖^2 + ∑ s : Finset (Fin J), ‖(colorDerivative m s p X : ℂ) * u‖^2 := by
  apply OAI.HardSphere.scalar_partition_ims
  · simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using colorFactor_partition hm X
  · have h := congrArg Complex.ofReal
      (colorDerivative_cancel m hm.2.2.2.1 p X hi ho)
    simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_zero,
      Complex.conj_ofReal] using h

theorem color_direction_ims {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} (u : Jet g J) (p : Direction J) :
    (∑ s : Finset (Fin J), ‖(colorJet hm s u).2 p‖^2) =
      ‖u.2 p‖^2 + ∑ s : Finset (Fin J), ‖colorDerivativeScalar hm s p u.1‖^2 := by
  simp_rw [OAI.IndicatorStrong.norm_sq_integral]
  rw [← integral_finsetSum Finset.univ (fun s _ =>
      (Lp.memLp ((colorJet hm s u).2 p)).integrable_norm_pow (by norm_num)),
    ← integral_finsetSum Finset.univ (fun s _ =>
      (Lp.memLp (colorDerivativeScalar hm s p u.1)).integrable_norm_pow (by norm_num)),
    ← integral_add ((Lp.memLp (u.2 p)).integrable_norm_pow (by norm_num))
      (integrable_finsetSum _ (fun s _ =>
        (Lp.memLp (colorDerivativeScalar hm s p u.1)).integrable_norm_pow (by norm_num)))]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun s => colorJet_snd_coe hm s u p),
    ae_all_iff.mpr (fun s => colorDerivativeScalar_coe hm s p u.1),
    masks_config_ae_differentiable hm J] with X hX hD hdiff
  simp only [hX, hD]
  exact color_scalar_direction_ims hm p X (hdiff p.1).1 (hdiff p.1).2 _ _

theorem color_error_integral {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} (u : Scalar g J) :
    (∑ p : Direction J, ∑ s : Finset (Fin J), ‖colorDerivativeScalar hm s p u‖^2) =
      ∫ X, particleSum (maskCost m) X * ‖u X‖^2 ∂configLaw g J := by
  simp_rw [OAI.IndicatorStrong.norm_sq_integral]
  have hi (p : Direction J) (s : Finset (Fin J)) :
      Integrable (fun X => ‖colorDerivativeScalar hm s p u X‖^2) (configLaw g J) :=
    (Lp.memLp _).integrable_norm_pow (by norm_num)
  simp_rw [← integral_finsetSum Finset.univ (fun s _ => hi _ s)]
  rw [← integral_finsetSum Finset.univ (fun p _ =>
    integrable_finsetSum _ (fun s _ => hi p s))]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun p =>
    ae_all_iff.mpr (fun s => colorDerivativeScalar_coe hm s p u))] with X hX
  simp_rw [hX, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    ← Finset.sum_mul, colorDerivative_partition m hm.2.2.2.1]
  rw [Fintype.sum_prod_type]
  simp only [particleSum, maskCost, Real.norm_eq_abs, sq_abs, Finset.sum_add_distrib]

theorem pure_color_ims {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} (u : Jet g J) :
    (∑ s : Finset (Fin J), kinetic (colorJet hm s u)) =
      kinetic u + ∫ X, particleSum (maskCost m) X * ‖u.1 X‖^2 ∂configLaw g J := by
  simp only [kinetic]
  rw [Finset.sum_comm]
  simp_rw [color_direction_ims hm u]
  rw [Finset.sum_add_distrib, color_error_integral]

end SFLean.Full.W.AFD27
