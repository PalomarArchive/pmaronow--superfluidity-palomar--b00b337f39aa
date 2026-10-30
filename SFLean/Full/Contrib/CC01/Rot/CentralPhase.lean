module

public import SFLean.Full.Contrib.CC01.Rot.EndpointCovariance

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.CC01.Rot
open SFLean.Full.Defs SFLean.Full.Magnetic SFLean.Full.W

theorem continuous_baseTrajectory (N : ℕ) : Continuous (MGX047.baseTrajectory N) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : (Paths.Direction N → C(Paths.Time, ℝ)) × Paths.Time =>
    fun i => MGX047.baseTrajectory N z.1 z.2 i)
  simp only [MGX047.baseTrajectory_apply]
  fun_prop

theorem measurable_centralPhase (p : Problem) : Measurable (MGX047.centralPhase p) := by
  unfold MGX047.centralPhase
  exact measurable_const.inner ((MGX047.measurable_euclideanArea p.N 0).comp
    (continuous_baseTrajectory p.N).measurable)

theorem integral_euclideanArea_zero (N : ℕ) (t : ℝ) (X : Paths.Start N) (a : Paths.R3)
    (ht : 0 < t) :
    (∫ w, euclideanArea a (euclideanTrajectory N t X w) ∂coordinateWiener N) = 0 := by
  letI := MGX047.probability_coordinateWiener N
  have hi (i : Fin N) : Integrable (fun w => Paths.singleArea a
      (Paths.containerParticlePath N (euclideanTrajectory N t X w) i)) (coordinateWiener N) := by
    simpa only [Function.comp_def, ← MGX047.particle_area_eq] using
      ((MGX019.N7FreeMomentStatement_holds t (X i) a ht).1.comp_measurePreserving
        (MGX047.particleNoise_preserving i)).integrable (by norm_num)
  unfold euclideanArea
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_eq_zero
  intro i _
  have hm := MGX047.particleNoise_preserving i
  have hmean := MGX019.N7FreeMomentStatement_holds t (X i) a ht
  have h := integral_map hm.measurable.aemeasurable
    (hm.map_eq.symm ▸ hmean.2.1.aestronglyMeasurable)
  rw [hm.map_eq] at h
  simpa only [← MGX047.particle_area_eq, hmean.2.2.1] using h.symm

theorem integral_centralPhase_zero (p : Problem) :
    (∫ w, MGX047.centralPhase p w ∂coordinateWiener p.N) = 0 := by
  letI := MGX047.probability_coordinateWiener p.N
  have hi := (MGX047.memLp_euclideanArea MGX019.N7FreeMomentStatement_holds p.N (1/2)
    (fun _ => 0) 0 (by norm_num)).integrable (by norm_num)
  unfold MGX047.centralPhase MGX047.baseTrajectory
  rw [integral_inner hi, integral_euclideanArea_zero p.N (1/2) (fun _ => 0) 0 (by norm_num),
    inner_zero_right]

attribute [local irreducible] liftedFreePath coordinateWiener MGX047.centralPhase

def centralAverage (p : Problem) (t : ℝ) (f : State p → ℂ) (X : State p) : ℂ :=
  ∫ w, (MGX047.centralPhase p w : ℂ) *
    f (Paths.projectConfiguration p.N p.M (liftedFreePath p t X w Paths.oneTime))
      ∂coordinateWiener p.N

theorem measurable_centralAverage {p : Problem} {f : State p → ℂ} (hf : Test p f) (t : ℝ) :
    Measurable (centralAverage p t f) := by
  letI := MGX047.probability_coordinateWiener p.N
  have hm := (((measurable_centralPhase p).comp measurable_snd).complex_ofReal).mul
    ((MGX048.test_continuous hf).measurable.comp (MGX047.measurable_endpoint p t))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem norm_centralAverage_le {p : Problem} {f : State p → ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hfb : ∀ X, ‖f X‖ ≤ B) (t : ℝ) (X : State p) :
    ‖centralAverage p t f X‖ ≤ (∫ w, ‖MGX047.centralPhase p w‖ ∂coordinateWiener p.N)*B := by
  letI := MGX047.probability_coordinateWiener p.N
  have hi := (MGX047.memLp_centralPhase MGX019.N7FreeMomentStatement_holds p).integrable
    (by norm_num)
  calc
    _ ≤ ∫ w, ‖MGX047.centralPhase p w‖ * B ∂coordinateWiener p.N := by
      apply norm_integral_le_of_norm_le (hi.norm.mul_const B)
      exact Eventually.of_forall fun w => by
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_left (hfb _) (norm_nonneg _)
    _ = _ := integral_mul_const _ _

theorem centralAverage_memLp {p : Problem} {f : State p → ℂ} (hf : Test p f) (t : ℝ) :
    MemLp (centralAverage p t f) 2 (Operators.torusLaw p.N p.M) := by
  letI := MGX047.finite_torusLaw p
  let fc : C(State p, ℂ) := ⟨f, MGX048.test_continuous hf⟩
  apply MemLp.of_bound (measurable_centralAverage hf t).aestronglyMeasurable
    ((∫ w, ‖MGX047.centralPhase p w‖ ∂coordinateWiener p.N)*‖fc‖)
  exact Eventually.of_forall fun X => norm_centralAverage_le (norm_nonneg fc)
    (ContinuousMap.norm_coe_le_norm fc) t X

theorem centralAverage_pointwise {p : Problem} {f : State p → ℂ} (hf : Test p f) (X : State p) :
    Tendsto (fun t : ℝ => centralAverage p t f X) (𝓝[>] 0) (𝓝 0) := by
  letI := MGX047.probability_coordinateWiener p.N
  let fc : C(State p, ℂ) := ⟨f, MGX048.test_continuous hf⟩
  have hi := (MGX047.memLp_centralPhase MGX019.N7FreeMomentStatement_holds p).integrable
    (by norm_num)
  have hm (t : ℝ) : Measurable (fun w => (MGX047.centralPhase p w : ℂ) *
      f (Paths.projectConfiguration p.N p.M (liftedFreePath p t X w Paths.oneTime))) :=
    (measurable_centralPhase p).complex_ofReal.mul
      (((MGX048.test_continuous hf).measurable.comp (MGX047.measurable_endpoint p t)).comp
        ((measurable_const (a := X)).prodMk measurable_id))
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := coordinateWiener p.N) (l := 𝓝[>] (0 : ℝ))
    (f := fun w => (MGX047.centralPhase p w : ℂ)*f X)
    (fun w => ‖MGX047.centralPhase p w‖*‖fc‖)
    (Eventually.of_forall fun t => (hm t).aestronglyMeasurable) ?_
    (hi.norm.mul_const ‖fc‖) ?_
  · simpa only [centralAverage, integral_mul_const, integral_complex_ofReal,
      integral_centralPhase_zero, Complex.ofReal_zero, zero_mul] using h
  · exact Eventually.of_forall fun t => Eventually.of_forall fun w => by
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm fc _) (norm_nonneg _)
  · exact Eventually.of_forall fun w => tendsto_const_nhds.mul
      (((MGX048.test_continuous hf).continuousAt.tendsto.comp
        (MGX047.tendsto_projected_trajectory p X w Paths.oneTime)).mono_left nhdsWithin_le_nhds)

theorem centralAverage_toL2_zero {p : Problem} {f : State p → ℂ} (hf : Test p f) :
    Tendsto (fun t : ℝ => toL2 (Operators.torusLaw p.N p.M) (centralAverage p t f))
      (𝓝[>] 0) (𝓝 0) := by
  letI := MGX047.finite_torusLaw p
  let fc : C(State p, ℂ) := ⟨f, MGX048.test_continuous hf⟩
  exact MGX047.tendsto_toL2_zero_of_bound (Operators.torusLaw p.N p.M)
    (fun t : ℝ => centralAverage p t f) (Eventually.of_forall (centralAverage_memLp hf))
    ((∫ w, ‖MGX047.centralPhase p w‖ ∂coordinateWiener p.N)*‖fc‖)
    (Eventually.of_forall fun t => Eventually.of_forall fun X => norm_centralAverage_le
      (norm_nonneg fc) (ContinuousMap.norm_coe_le_norm fc) t X)
    (Eventually.of_forall (centralAverage_pointwise hf))

end SFLean.Full.Contrib.CC01.Rot
