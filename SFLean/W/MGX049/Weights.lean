module

public import SFLean.W.MGX049.Foundations
public import OAI.Analysis.HardSphere.Bridges.WienerStart

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX049
open SFLean.Full.Defs SFLean.Full.Magnetic

abbrev Noise (p : Problem) := Paths.Direction p.N → C(Paths.Time, ℝ)

theorem torus_finite (p : Problem) : IsFiniteMeasure (Operators.torusLaw p.N p.M) := by
  rw [torusLaw_eq]
  infer_instance

theorem time_probability : IsProbabilityMeasure timeLaw := by
  letI : IsProbabilityMeasure (Operators.realLebesgue.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by simp [realLaw_eq]⟩
  unfold timeLaw
  infer_instance

theorem representative_measurable (N : ℕ) (M : Length) :
    Measurable (Paths.representative N M) := by
  letI : Fact (0 < M.val) := ⟨M.property⟩
  apply measurable_pi_lambda
  intro i
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp
  apply measurable_pi_lambda
  intro c
  exact measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco M.val 0).measurable.comp
      ((measurable_pi_apply c).comp (measurable_pi_apply i)))

theorem liftedFreePath_measurable (p : Problem) (t : ℝ) :
    Measurable (fun z : Noise p × State p => liftedFreePath p t z.2 z.1) := by
  have hc : Continuous (fun z : Paths.Start p.N × Noise p =>
      euclideanTrajectory p.N t z.1 z.2) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : (Paths.Start p.N × Noise p) × Paths.Time =>
      fun i => z.1.1 i + Real.sqrt (2*t) • WithLp.toLp 2 (fun c => z.1.2 (i,c) z.2))
    fun_prop
  exact hc.measurable.comp
    (((representative_measurable p.N p.M).comp measurable_snd).prodMk measurable_fst)

theorem euclideanArea_measurable (N : ℕ) (a : R3) :
    Measurable (euclideanArea (N := N) a) := by
  apply Finset.measurable_sum
  intro i _
  apply (PATH007.AreaBorelStatement_holds a).1.comp
  apply Continuous.measurable
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : Paths.ContainerPath N × Paths.Time => z.1 z.2 i)
  fun_prop

def freeWeight (p : Problem) (t : ℝ) (z : Noise p × State p) : ℂ :=
  Complex.exp (-Complex.I * (freePhase p t z.2 z.1 : ℂ) -
    (freePotential p t z.2 z.1 : ℂ))

def killedWeight (p : Problem) (t : ℝ) (z : Noise p × State p) : ℂ :=
  {z : Noise p × State p | trajectory p t z.1 z.2 ∈ survival p}.indicator
    (freeWeight p t) z

def killedLiftAverage (p : Problem) (t : ℝ) (f : State p → ℂ) (X : State p) : ℂ :=
  ∫ w, killedWeight p t (w, X) * f (trajectory p t w X Paths.oneTime)
    ∂coordinateWiener p.N

theorem freeAverage_eq (p : Problem) (t : ℝ) (f : State p → ℂ) (X : State p) :
    freeAverage p t f X =
      ∫ w, freeWeight p t (w, X) * f (trajectory p t w X Paths.oneTime)
        ∂coordinateWiener p.N := by
  simp only [freeAverage, freeWeight, projected_liftedFreePath]

theorem freeWeight_measurable (p : Problem) (hp : Valid p) (t : ℝ) :
    Measurable (freeWeight p t) := by
  letI := time_probability
  have hphase : Measurable (fun z : Noise p × State p => freePhase p t z.2 z.1) := by
    exact (measurable_const.inner
      ((euclideanArea_measurable p.N p.center).comp (liftedFreePath_measurable p t)))
  have hpot : Measurable (fun z : Noise p × State p => freePotential p t z.2 z.1) := by
    simp only [freePotential, projected_liftedFreePath]
    apply Measurable.const_mul
    have hm : Measurable (fun z : (Noise p × State p) × Paths.Time =>
        p.potential (trajectory p t z.1.1 z.1.2 z.2)) :=
      hp.2.2.2.1.comp
        (((trajectory_continuous p t).comp continuous_fst).eval continuous_snd).measurable
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  exact Complex.measurable_exp.comp
    ((measurable_const.mul (Complex.measurable_ofReal.comp hphase)).sub
      (Complex.measurable_ofReal.comp hpot))

theorem killedWeight_measurable (p : Problem) (hp : Valid p) (t : ℝ) :
    Measurable (killedWeight p t) :=
  (freeWeight_measurable p hp t).indicator
    ((survivalMeasurable p hp).preimage (trajectory_continuous p t).measurable)

theorem freeWeight_bound (p : Problem) (hp : Valid p) {t : ℝ} (ht : 0 ≤ t)
    (z : Noise p × State p) : ‖freeWeight p t z‖ ≤ Real.exp (p.bound*t) := by
  letI := time_probability
  have hnorm : ‖∫ s, p.potential (trajectory p t z.1 z.2 s) ∂timeLaw‖ ≤ p.bound := by
    simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
      norm_integral_le_of_norm_le_const (μ := timeLaw)
        (ae_of_all _ (fun s => (show
          ‖p.potential (trajectory p t z.1 z.2 s)‖ ≤ p.bound from hp.2.2.2.2.2.1 _)))
  rw [freeWeight, Complex.norm_exp]
  simp only [Complex.sub_re, Complex.neg_re, Complex.mul_re,
    Complex.I_re, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
    mul_zero, zero_mul, sub_self, neg_zero, zero_sub]
  apply Real.exp_le_exp.mpr
  simp only [freePotential, projected_liftedFreePath]
  have hb := (neg_le_abs (∫ s, p.potential (trajectory p t z.1 z.2 s) ∂timeLaw)).trans hnorm
  nlinarith

theorem killedWeight_bound (p : Problem) (hp : Valid p) {t : ℝ} (ht : 0 ≤ t)
    (z : Noise p × State p) : ‖killedWeight p t z‖ ≤ Real.exp (p.bound*t) := by
  classical
  by_cases hz : trajectory p t z.1 z.2 ∈ survival p
  · rw [killedWeight, indicator_of_mem
      (show z ∈ {z : Noise p × State p | trajectory p t z.1 z.2 ∈ survival p} from hz)]
    exact freeWeight_bound p hp ht z
  · simp [killedWeight, hz, (Real.exp_pos _).le]

theorem weight_trajectory (p : Problem) (hp : Valid p) (t : ℝ) :
    ∀ᵐ w ∂coordinateWiener p.N, ∀ X : State p,
      multiplier p t (trajectory p t w X) = killedWeight p t (w, X) := by
  filter_upwards [OAI.HardSphere.coordinateWiener_start_zero p.N] with w hw X
  exact multiplier_trajectory p hp t X w hw

end SFLean.Full.W.MGX049
