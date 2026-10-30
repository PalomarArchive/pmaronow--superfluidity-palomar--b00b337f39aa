module

public import SFLean.Full.Contrib.CC01.Rot.SquareL2

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.CC01.Rot
open SFLean.Full.Defs SFLean.Full.Magnetic SFLean.Full.W

theorem endpoint_scalar_memLp :
    MemLp (fun w : C(Paths.Time, ℝ) => w Paths.oneTime) 2 Paths.wiener := by
  rw [Paths.wiener, memLp_map_measure_iff
    (ContinuousMap.measurable_eval Paths.oneTime).aestronglyMeasurable
    Paths.measurable_wienerPath.aemeasurable]
  exact ARW019.scalar_memLp Paths.oneTime (by norm_num)

theorem endpoint_scalar_mean :
    (∫ w : C(Paths.Time, ℝ), w Paths.oneTime ∂Paths.wiener) = 0 := by
  rw [Paths.wiener, integral_map Paths.measurable_wienerPath.aemeasurable
    (ContinuousMap.measurable_eval Paths.oneTime).aestronglyMeasurable]
  exact OAI.HardSphere.Wiener.path_mean Paths.oneTime

theorem endpoint_scalar_square :
    (∫ w : C(Paths.Time, ℝ), (w Paths.oneTime)^2 ∂Paths.wiener) = 1 := by
  rw [Paths.wiener, integral_map Paths.measurable_wienerPath.aemeasurable
    ((ContinuousMap.measurable_eval Paths.oneTime).pow_const 2).aestronglyMeasurable]
  simpa only [pow_two, Paths.oneTime, min_self] using
    ARW019.scalar_product Paths.oneTime Paths.oneTime

theorem endpoint_coordinate_memLp (N : ℕ) (d : Paths.Direction N) :
    MemLp (fun w : Paths.Direction N → C(Paths.Time, ℝ) => w d Paths.oneTime)
      2 (coordinateWiener N) := by
  letI := MGX013.wiener_probability
  exact endpoint_scalar_memLp.comp_measurePreserving
    (measurePreserving_eval (fun _ : Paths.Direction N => Paths.wiener) d)

theorem endpoint_coordinate_product (N : ℕ) (d e : Paths.Direction N) :
    (∫ w : Paths.Direction N → C(Paths.Time, ℝ), w d Paths.oneTime * w e Paths.oneTime
      ∂coordinateWiener N) = if d = e then 1 else 0 := by
  letI := MGX013.wiener_probability
  by_cases hde : d = e
  · subst e
    simp only [ite_true]
    simp only [← pow_two]
    rw [coordinateWiener, integral_comp_eval (μ := fun _ : Paths.Direction N => Paths.wiener)
      (i := d) (f := fun w : C(Paths.Time, ℝ) => w Paths.oneTime ^ 2)
      endpoint_scalar_memLp.integrable_sq.aestronglyMeasurable]
    exact endpoint_scalar_square
  · have hi := (ProbabilityTheory.iIndepFun_pi
      (μ := fun _ : Paths.Direction N => Paths.wiener)
      (X := fun _ => id) (fun _ => aemeasurable_id)).indepFun hde
    have hm (d : Paths.Direction N) : AEMeasurable (fun w : C(Paths.Time, ℝ) => w Paths.oneTime)
        ((coordinateWiener N).map (fun w => w d)) := by
      exact (ContinuousMap.measurable_eval Paths.oneTime).aemeasurable
    have h := (hi.comp₀ (measurable_pi_apply d).aemeasurable
      (measurable_pi_apply e).aemeasurable (hm d) (hm e)).integral_fun_mul_eq_mul_integral
      (endpoint_coordinate_memLp N d).aestronglyMeasurable
      (endpoint_coordinate_memLp N e).aestronglyMeasurable
    simp only [Function.comp_def, id_eq] at h
    simpa only [if_neg hde, coordinateWiener, integral_comp_eval
      (μ := fun _ : Paths.Direction N => Paths.wiener) (i := d)
      (f := fun w : C(Paths.Time, ℝ) => w Paths.oneTime)
      endpoint_scalar_memLp.aestronglyMeasurable,
      integral_comp_eval (μ := fun _ : Paths.Direction N => Paths.wiener) (i := e)
      (f := fun w : C(Paths.Time, ℝ) => w Paths.oneTime)
      endpoint_scalar_memLp.aestronglyMeasurable, endpoint_scalar_mean, zero_mul] using h

theorem endpoint_linear_square (N : ℕ) (a : Paths.Direction N → ℝ) :
    (∫ w : Paths.Direction N → C(Paths.Time, ℝ), (∑ d, a d * w d Paths.oneTime)^2
      ∂coordinateWiener N) = ∑ d, a d ^ 2 := by
  have hi (d e : Paths.Direction N) : Integrable
      (fun w : Paths.Direction N → C(Paths.Time, ℝ) =>
        (a d * a e) * (w d Paths.oneTime * w e Paths.oneTime)) (coordinateWiener N) :=
    ((endpoint_coordinate_memLp N d).integrable_mul (endpoint_coordinate_memLp N e)).const_mul _
  calc
    _ = ∫ w, ∑ d, ∑ e, (a d*a e)*(w d Paths.oneTime*w e Paths.oneTime)
        ∂coordinateWiener N := by
      apply integral_congr_ae
      exact Eventually.of_forall fun w => by
        dsimp only
        rw [pow_two, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro d _
        apply Finset.sum_congr rfl
        intro e _
        ring
    _ = ∑ d, ∑ e, (a d*a e) *
        (∫ w, w d Paths.oneTime*w e Paths.oneTime ∂coordinateWiener N) := by
      rw [integral_finsetSum _ (fun d _ => integrable_finsetSum _ (fun e _ => hi d e))]
      apply Finset.sum_congr rfl
      intro d _
      rw [integral_finsetSum _ (fun e _ => hi d e)]
      simp only [integral_const_mul]
    _ = _ := by
      simp only [endpoint_coordinate_product, mul_ite, mul_one, mul_zero]
      simp [pow_two]

theorem inner_cross_coordinates (n v z : Paths.R3) :
    inner ℝ n (Paths.cross3 v z) = ∑ c : Fin 3, Paths.cross3 n v c * z c := by
  simp [PiLp.inner_apply, Paths.cross3, crossProduct, Fin.sum_univ_succ]
  <;> ring

theorem endpointPhase_eq_linear (p : Problem) (X : State p) :
    endpointPhase p X =ᵐ[coordinateWiener p.N]
      fun w => ∑ d : Paths.Direction p.N, coefficient p X d * w d Paths.oneTime := by
  filter_upwards [MGX014.N3ConvergenceStatement_holds p.N (1/2) (fun _ => 0) (by norm_num),
    MGX013.coordinateWiener_start_zero p.N] with w hw h0
  have harea : euclideanArea p.center (liftedFreePath p (1/2) X w) =
      euclideanArea 0 (MGX047.baseTrajectory p.N w) +
      ∑ i : Fin p.N, (1/2 : ℝ) • Paths.cross3
        (Paths.representative p.N p.M X i-p.center)
        (WithLp.toLp 2 (fun c => w (i,c) Paths.oneTime)) := by
    unfold euclideanArea
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have h := MGX047.singleArea_affine p.center (Paths.representative p.N p.M X i) 1
      (Paths.containerParticlePath p.N (MGX047.baseTrajectory p.N w) i) (hw i)
    have hz : Paths.containerParticlePath p.N (MGX047.baseTrajectory p.N w) i Paths.zeroTime = 0 := by
      ext c
      simpa only [Paths.containerParticlePath, ContinuousMap.coe_mk, MGX047.baseTrajectory_apply,
        PiLp.zero_apply] using h0 (i,c)
    rw [hz, sub_zero] at h
    simp only [one_pow, one_smul] at h
    have hone : Paths.containerParticlePath p.N (MGX047.baseTrajectory p.N w) i Paths.oneTime =
        WithLp.toLp 2 (fun c => w (i,c) Paths.oneTime) := MGX047.baseTrajectory_apply _ _ _ _
    rw [hone] at h
    rw [liftedFreePath, MGX047.particle_trajectory_eq_affine]
    norm_num
    exact h
  unfold endpointPhase freePhase MGX047.centralPhase
  rw [harea, inner_add_right, add_sub_cancel_left, inner_sum]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_right, inner_cross_coordinates, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  simp only [coefficient]
  ring

theorem endpointPhaseCovariance_holds : EndpointPhaseCovarianceStatement := by
  intro p X
  calc
    _ = ∫ w, (∑ d : Paths.Direction p.N, coefficient p X d * w d Paths.oneTime)^2
        ∂coordinateWiener p.N := integral_congr_ae ((endpointPhase_eq_linear p X).fun_comp
          (fun x : ℝ => x^2))
    _ = _ := endpoint_linear_square p.N (coefficient p X)

end SFLean.Full.Contrib.CC01.Rot
