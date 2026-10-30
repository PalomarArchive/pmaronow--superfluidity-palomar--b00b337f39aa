module

public import SFLean.Full.Thermal.Spatial.QuantumLeaves
public import Mathlib.MeasureTheory.Function.SimpleFuncDense
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SFLean.Full.W.THW078

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem finite_measure_of_positive_tilt_moment {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (G : α → ℝ) (M : ℝ) (hbound : ∀ x, |G x| ≤ M)
    (hpos : 0 < ∫ x, Real.exp (2 * G x) ∂μ) : IsFiniteMeasure μ := by
  have hi : Integrable (fun x => Real.exp (2 * G x)) μ :=
    Integrable.of_integral_ne_zero (ne_of_gt hpos)
  have hc : Integrable (fun _ : α => Real.exp (-2 * M)) μ := by
    apply hi.mono' aestronglyMeasurable_const
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hx := (abs_le.mp (hbound x)).1
    linarith
  exact (integrable_const_iff_isFiniteMeasure (Real.exp_ne_zero _)).mp hc

theorem bounded_simple_approximation {α : Type*} [MeasurableSpace α]
    (G : α → ℝ) (hG : Measurable G) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x, |G x| ≤ M) :
    ∃ F : ℕ → SimpleFunc α ℝ,
      (∀ n x, |F n x| ≤ M) ∧
      ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (G x)) := by
  let hzero : (0 : ℝ) ∈ Icc (-M) M := ⟨by linarith, hM⟩
  let F := SimpleFunc.approxOn G hG (Icc (-M) M) 0 hzero
  refine ⟨F, ?_, ?_⟩
  · intro n x
    exact abs_le.mpr (SimpleFunc.approxOn_mem hG hzero n x)
  · intro x
    exact SimpleFunc.tendsto_approxOn hG hzero
      (subset_closure (abs_le.mp (hbound x)))

theorem bounded_tilt_integrable {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (G : α → ℝ) (hG : Measurable G)
    (M : ℝ) (hbound : ∀ x, |G x| ≤ M) :
    Integrable (fun x => Real.exp (2 * G x)) μ ∧
      Integrable (fun x => G x * Real.exp (2 * G x)) μ := by
  have hb (x : α) : Real.exp (2 * G x) ≤ Real.exp (2 * M) :=
    Real.exp_le_exp.mpr (by have hx := (abs_le.mp (hbound x)).2; linarith)
  constructor
  · apply (integrable_const (Real.exp (2 * M))).mono'
      ((hG.const_mul 2).exp.aestronglyMeasurable)
    exact Eventually.of_forall (fun x => by simpa using hb x)
  · apply (integrable_const (M * Real.exp (2 * M))).mono'
      ((hG.mul (hG.const_mul 2).exp).aestronglyMeasurable)
    apply Eventually.of_forall
    intro x
    change ‖G x * Real.exp (2 * G x)‖ ≤ M * Real.exp (2 * M)
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] using
      mul_le_mul (hbound x) (hb x) (Real.exp_pos _).le
        ((abs_nonneg _).trans (hbound x))

theorem bounded_tilt_integrals_tendsto {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (F : ℕ → α → ℝ) (G : α → ℝ)
    (hF : ∀ n, Measurable (F n)) (M : ℝ) (hbound : ∀ n x, |F n x| ≤ M)
    (hlim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (G x))) :
    Tendsto (fun n => ∫ x, Real.exp (2 * F n x) ∂μ) atTop
      (𝓝 (∫ x, Real.exp (2 * G x) ∂μ)) ∧
    Tendsto (fun n => ∫ x, F n x * Real.exp (2 * F n x) ∂μ) atTop
      (𝓝 (∫ x, G x * Real.exp (2 * G x) ∂μ)) := by
  have hb (n : ℕ) (x : α) : Real.exp (2 * F n x) ≤ Real.exp (2 * M) :=
    Real.exp_le_exp.mpr (by have hx := (abs_le.mp (hbound n x)).2; linarith)
  have he (x : α) : Tendsto (fun n => Real.exp (2 * F n x)) atTop
      (𝓝 (Real.exp (2 * G x))) :=
    Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul (hlim x))
  constructor
  · apply tendsto_integral_of_dominated_convergence (fun _ => Real.exp (2 * M))
      (fun n => ((hF n).const_mul 2).exp.aestronglyMeasurable)
      (integrable_const _)
    · intro n
      exact Eventually.of_forall (fun x => by simpa using hb n x)
    · exact Eventually.of_forall he
  · apply tendsto_integral_of_dominated_convergence (fun _ => M * Real.exp (2 * M))
      (fun n => ((hF n).mul ((hF n).const_mul 2).exp).aestronglyMeasurable)
      (integrable_const _)
    · intro n
      apply Eventually.of_forall
      intro x
      change ‖F n x * Real.exp (2 * F n x)‖ ≤ M * Real.exp (2 * M)
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] using
        mul_le_mul (hbound n x) (hb n x) (Real.exp_pos _).le
          ((abs_nonneg _).trans (hbound n x))
    · exact Eventually.of_forall (fun x => (hlim x).mul (he x))

theorem classical_tilt_cost_tendsto {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (F : ℕ → α → ℝ) (G : α → ℝ)
    (hF : ∀ n, Measurable (F n)) (M : ℝ) (hbound : ∀ n x, |F n x| ≤ M)
    (hlim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (G x)))
    (hpos : 0 < ∫ x, Real.exp (2 * G x) ∂μ) :
    Tendsto (fun n =>
      2 * ((∫ x, F n x * Real.exp (2 * F n x) ∂μ) /
        (∫ x, Real.exp (2 * F n x) ∂μ)) -
        Real.log (∫ x, Real.exp (2 * F n x) ∂μ)) atTop
      (𝓝 (2 * ((∫ x, G x * Real.exp (2 * G x) ∂μ) /
        (∫ x, Real.exp (2 * G x) ∂μ)) -
        Real.log (∫ x, Real.exp (2 * G x) ∂μ))) := by
  obtain ⟨hi, hj⟩ := bounded_tilt_integrals_tendsto μ F G hF M hbound hlim
  exact (tendsto_const_nhds.mul (hj.div hi (ne_of_gt hpos))).sub
    ((Real.continuousAt_log (ne_of_gt hpos)).tendsto.comp hi)

theorem classical_tilt_simple_approximation (p : Parameters)
    (d : ThermalData p.geometry) (G : Config p.N → ℝ)
    (hG : multiplierValid p.geometry p.N G) (hpos : 0 < tiltMoment p d G) :
    ∃ F : ℕ → SimpleFunc (Config p.N) ℝ,
      (∃ M : ℝ, ∀ n X, |F n X| ≤ M) ∧
      (∀ X, Tendsto (fun n => F n X) atTop (𝓝 (G X))) ∧
      (∀ n, Integrable (fun X => Real.exp (2 * F n X)) (equilibriumLaw p d) ∧
        Integrable (fun X => F n X * Real.exp (2 * F n X)) (equilibriumLaw p d) ∧
        0 < tiltMoment p d (F n)) ∧
      Tendsto (fun n => tiltMoment p d (F n)) atTop (𝓝 (tiltMoment p d G)) ∧
      Tendsto (fun n => classicalTiltMean p d (F n)) atTop (𝓝 (classicalTiltMean p d G)) ∧
      Tendsto (fun n => 2 * classicalTiltMean p d (F n) - Real.log (tiltMoment p d (F n)))
        atTop (𝓝 (2 * classicalTiltMean p d G - Real.log (tiltMoment p d G))) := by
  obtain ⟨L, hL⟩ := hG.2.2.1
  obtain ⟨M, hM⟩ := hG.2.2.2
  have hmeas : Measurable G := hL.continuous.measurable
  let : IsFiniteMeasure (equilibriumLaw p d) :=
    finite_measure_of_positive_tilt_moment (equilibriumLaw p d) G M hM hpos
  have hμ : equilibriumLaw p d ≠ 0 := by
    intro hz
    simp only [tiltMoment, hz, integral_zero_measure, lt_self_iff_false] at hpos
  let : NeZero (equilibriumLaw p d) := ⟨hμ⟩
  have hbound : ∀ X, |G X| ≤ max M 0 := fun X => (hM X).trans (le_max_left _ _)
  obtain ⟨F, hFbound, hFlim⟩ :=
    bounded_simple_approximation G hmeas (le_max_right M 0) hbound
  obtain ⟨hi, hj⟩ := bounded_tilt_integrals_tendsto (equilibriumLaw p d)
    (fun n => F n) G (fun n => (F n).measurable) (max M 0) hFbound hFlim
  refine ⟨F, ⟨max M 0, hFbound⟩, hFlim, ?_, hi, ?_, ?_⟩
  · intro n
    obtain ⟨hie, hiw⟩ := bounded_tilt_integrable (equilibriumLaw p d)
      (F n) (F n).measurable (max M 0) (hFbound n)
    exact ⟨hie, hiw, integral_exp_pos hie⟩
  · exact hj.div hi (ne_of_gt hpos)
  · exact classical_tilt_cost_tendsto (equilibriumLaw p d)
      (fun n => F n) G (fun n => (F n).measurable) (max M 0) hFbound hFlim hpos

theorem tilted_law_mean {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (G : α → ℝ) (hG : Measurable G) (M : ℝ) (hbound : ∀ x, |G x| ≤ M)
    (hpos : 0 < ∫ x, Real.exp (2 * G x) ∂μ) :
    Integrable G (μ.withDensity (fun x => ENNReal.ofReal
      (Real.exp (2 * G x) / (∫ y, Real.exp (2 * G y) ∂μ)))) ∧
    (∫ x, G x ∂μ.withDensity (fun x => ENNReal.ofReal
      (Real.exp (2 * G x) / (∫ y, Real.exp (2 * G y) ∂μ)))) =
      (∫ x, G x * Real.exp (2 * G x) ∂μ) / (∫ x, Real.exp (2 * G x) ∂μ) := by
  let : IsFiniteMeasure μ := finite_measure_of_positive_tilt_moment μ G M hbound hpos
  have hweight : Measurable (fun x => ENNReal.ofReal
      (Real.exp (2 * G x) / (∫ y, Real.exp (2 * G y) ∂μ))) :=
    ENNReal.measurable_ofReal.comp ((hG.const_mul 2).exp.div_const _)
  have hreal (x : α) : (ENNReal.ofReal
      (Real.exp (2 * G x) / (∫ y, Real.exp (2 * G y) ∂μ))).toReal =
      Real.exp (2 * G x) / (∫ y, Real.exp (2 * G y) ∂μ) :=
    ENNReal.toReal_ofReal ((div_pos (Real.exp_pos _) hpos).le)
  have heq : (fun x => Real.exp (2 * G x) /
      (∫ y, Real.exp (2 * G y) ∂μ) * G x) =
      (fun x => (G x * Real.exp (2 * G x)) /
        (∫ y, Real.exp (2 * G y) ∂μ)) := by
    funext x
    ring
  constructor
  · rw [integrable_withDensity_iff_integrable_smul' hweight
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    simp_rw [hreal, smul_eq_mul]
    rw [heq]
    exact (bounded_tilt_integrable μ G hG M hbound).2.div_const _
  · rw [integral_withDensity_eq_integral_toReal_smul hweight
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    simp_rw [hreal, smul_eq_mul]
    change (∫ x, (fun x => Real.exp (2 * G x) /
      (∫ y, Real.exp (2 * G y) ∂μ) * G x) x ∂μ) = _
    rw [heq, integral_div]

theorem expect_eq_classicalTiltMean_of_positionLaw (p : Parameters)
    (d : ThermalData p.geometry) (G : Config p.N → ℝ)
    (σ : State p.geometry p.N) (hG : Measurable G) (M : ℝ)
    (hbound : ∀ X, |G X| ≤ M) (hpos : 0 < tiltMoment p d G)
    (hlaw : positionLaw σ = (equilibriumLaw p d).withDensity
      (fun X => ENNReal.ofReal (Real.exp (2 * G X) / tiltMoment p d G))) :
    Integrable G (positionLaw σ) ∧ expect σ G = classicalTiltMean p d G := by
  obtain ⟨hi, hm⟩ := tilted_law_mean (equilibriumLaw p d) G hG M hbound hpos
  rw [hlaw]
  exact ⟨hi, by simpa only [expect, hlaw, classicalTiltMean, tiltMoment] using hm⟩

end SFLean.Full.W.THW078
