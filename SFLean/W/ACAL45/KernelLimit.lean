module

public import SFLean.Full.Contrib.ACAL.Quantum
public import SFLean.W.THW078.ClassicalApproximation

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace SFLean.Full.W.ACAL45
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem bounded_pointwise_limit {α : Type*} (F : ℕ → α → ℝ) (G : α → ℝ)
    (M : ℝ) (hbound : ∀ n x, |F n x| ≤ M)
    (hlim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (G x))) :
    ∀ x, |G x| ≤ M := by
  intro x
  exact le_of_tendsto ((continuous_abs.tendsto _).comp (hlim x))
    (Eventually.of_forall (fun n => hbound n x))

theorem halfKernel_measurable_left {g : Geometry} {j : ℕ}
    (σ : State g j) (X : Config j) : Measurable (halfKernel σ X) := by
  apply Measurable.tsum
  intro k
  exact measurable_const.mul
    (continuous_star.measurable.comp (Lp.stronglyMeasurable (σ.vector k).1).measurable)

theorem halfKernel_measurable_right {g : Geometry} {j : ℕ}
    (σ : State g j) (Y : Config j) : Measurable (fun X => halfKernel σ X Y) := by
  apply Measurable.tsum
  intro k
  exact (measurable_const.mul (Lp.stronglyMeasurable (σ.vector k).1).measurable).mul_const _

theorem bounded_kernel_integrals_tendsto {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (a b : α → ℂ) (ha : Measurable a) (hb : Measurable b)
    (F : ℕ → α → ℝ) (G : α → ℝ) (hF : ∀ n, Measurable (F n))
    (M : ℝ) (hbound : ∀ n x, |F n x| ≤ M)
    (hlim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (G x)))
    (hi : Integrable (fun x => a x * (Real.exp (2 * G x) : ℂ) * b x) μ) :
    Tendsto (fun n => ∫ x, a x * (Real.exp (2 * F n x) : ℂ) * b x ∂μ) atTop
      (𝓝 (∫ x, a x * (Real.exp (2 * G x) : ℂ) * b x ∂μ)) := by
  have hG := bounded_pointwise_limit F G M hbound hlim
  apply tendsto_integral_of_dominated_convergence
    (fun x => Real.exp (4 * M) * ‖a x * (Real.exp (2 * G x) : ℂ) * b x‖)
    (fun n => ((ha.mul (Complex.continuous_ofReal.measurable.comp
      ((hF n).const_mul 2).exp)).mul hb).aestronglyMeasurable)
    (hi.norm.const_mul _)
  · intro n
    apply Eventually.of_forall
    intro x
    change ‖a x * (Real.exp (2 * F n x) : ℂ) * b x‖ ≤
      Real.exp (4 * M) * ‖a x * (Real.exp (2 * G x) : ℂ) * b x‖
    have he : Real.exp (2 * F n x) ≤ Real.exp (4 * M) * Real.exp (2 * G x) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hn := (abs_le.mp (hbound n x)).2
      have hg := (abs_le.mp (hG x)).1
      linarith
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    calc
      ‖a x‖ * Real.exp (2 * F n x) * ‖b x‖ ≤
          ‖a x‖ * (Real.exp (4 * M) * Real.exp (2 * G x)) * ‖b x‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left he (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
  · apply Eventually.of_forall
    intro x
    have he := (Real.continuous_exp.tendsto (2 * G x)).comp
      (tendsto_const_nhds.mul (hlim x))
    exact (tendsto_const_nhds.mul
      (Complex.continuous_ofReal.continuousAt.tendsto.comp he)).mul tendsto_const_nhds

theorem companion_kernels_tendsto (p : Parameters) (d : ThermalData p.geometry)
    (G : Config p.N → ℝ) (τ : State p.geometry p.N)
    (F : ℕ → Config p.N → ℝ) (τs : ℕ → State p.geometry p.N)
    (hpos : 0 < tiltMoment p d G) (_hposSeq : ∀ n, 0 < tiltMoment p d (F n))
    (hc : companionRelation p d G τ)
    (M : ℝ) (hbound : ∀ n X, |F n X| ≤ M) (hF : ∀ n, Measurable (F n))
    (hcs : ∀ n, companionRelation p d (F n) (τs n))
    (hlim : ∀ X, Tendsto (fun n => F n X) atTop (𝓝 (G X))) :
    ∀ᵐ X ∂configLaw p.geometry p.N, ∀ᵐ Y ∂configLaw p.geometry p.N,
      Tendsto (fun n => stateKernel (τs n) X Y) atTop (𝓝 (stateKernel τ X Y)) := by
  have hG := bounded_pointwise_limit F G M hbound hlim
  let : IsFiniteMeasure (equilibriumLaw p d) :=
    THW078.finite_measure_of_positive_tilt_moment (equilibriumLaw p d) G M hG hpos
  have hm : Tendsto (fun n => tiltMoment p d (F n)) atTop (𝓝 (tiltMoment p d G)) :=
    (THW078.bounded_tilt_integrals_tendsto (equilibriumLaw p d) F G hF M hbound hlim).1
  have hms : Tendsto (fun n => (tiltMoment p d (F n) : ℂ)) atTop
      (𝓝 (tiltMoment p d G : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hm
  have hs : ∀ᵐ X ∂configLaw p.geometry p.N, ∀ n,
      ∀ᵐ Y ∂configLaw p.geometry p.N,
        Integrable (fun Z => halfKernel (gibbs p d p.N (fun _ => 0)) X Z *
          (Real.exp (2 * F n Z) : ℂ) * halfKernel (gibbs p d p.N (fun _ => 0)) Z Y)
          (configLaw p.geometry p.N) ∧
        stateKernel (τs n) X Y = (∫ Z,
          halfKernel (gibbs p d p.N (fun _ => 0)) X Z *
          (Real.exp (2 * F n Z) : ℂ) * halfKernel (gibbs p d p.N (fun _ => 0)) Z Y
          ∂configLaw p.geometry p.N) / (tiltMoment p d (F n) : ℂ) :=
    ae_all_iff.mpr hcs
  filter_upwards [hc, hs] with X hX hXs
  have hYs := ae_all_iff.mpr hXs
  filter_upwards [hX, hYs] with Y hY hYs
  simp only [(hYs _).2, hY.2]
  exact (bounded_kernel_integrals_tendsto (configLaw p.geometry p.N)
    (halfKernel (gibbs p d p.N (fun _ => 0)) X)
    (fun Z => halfKernel (gibbs p d p.N (fun _ => 0)) Z Y)
    (halfKernel_measurable_left _ X) (halfKernel_measurable_right _ Y)
    F G hF M hbound hlim hY.1).div hms (by exact_mod_cast hpos.ne')

end SFLean.Full.W.ACAL45
