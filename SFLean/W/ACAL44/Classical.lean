module

public import SFLean.Full.Contrib.ACAL.Quantum
public import SFLean.W.THW078.ClassicalApproximation

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SFLean.Full.W.ACAL44

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem bounded_symmetric_simple_approximation {j : ℕ} (G : Config j → ℝ)
    (hG : Measurable G) (hsym : symmetricReal j G) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ X, |G X| ≤ M) :
    ∃ F : ℕ → SimpleFunc (Config j) ℝ,
      (∀ n X, |F n X| ≤ M) ∧ (∀ n, symmetricReal j (F n)) ∧
      ∀ X, Tendsto (fun n => F n X) atTop (𝓝 (G X)) := by
  let hzero : (0 : ℝ) ∈ Icc (-M) M := ⟨by linarith, hM⟩
  let Q := SimpleFunc.approxOn (id : ℝ → ℝ) measurable_id (Icc (-M) M) 0 hzero
  let F : ℕ → SimpleFunc (Config j) ℝ := fun n => (Q n).comp G hG
  refine ⟨F, ?_, ?_, ?_⟩
  · intro n X
    exact abs_le.mpr (SimpleFunc.approxOn_mem measurable_id hzero n (G X))
  · intro n π X
    change Q n (G (fun i => X (π i))) = Q n (G X)
    rw [hsym π X]
  · intro X
    exact SimpleFunc.tendsto_approxOn measurable_id hzero
      (subset_closure (abs_le.mp (hbound X)))

theorem symmetric_classical_tilt_simple_approximation (p : Parameters)
    (d : ThermalData p.geometry) (G : Config p.N → ℝ)
    (hG : multiplierValid p.geometry p.N G) (hpos : 0 < tiltMoment p d G) :
    ∃ F : ℕ → SimpleFunc (Config p.N) ℝ,
      (∃ M : ℝ, ∀ n X, |F n X| ≤ M) ∧
      (∀ n, symmetricReal p.N (F n) ∧
        Integrable (fun X => Real.exp (2 * F n X)) (equilibriumLaw p d) ∧
        Integrable (fun X => F n X * Real.exp (2 * F n X)) (equilibriumLaw p d) ∧
        0 < tiltMoment p d (F n)) ∧
      (∀ X, Tendsto (fun n => F n X) atTop (𝓝 (G X))) ∧
      Tendsto (fun n => 2 * classicalTiltMean p d (F n) -
        Real.log (tiltMoment p d (F n))) atTop
        (𝓝 (2 * classicalTiltMean p d G - Real.log (tiltMoment p d G))) := by
  obtain ⟨L, hL⟩ := hG.2.2.1
  obtain ⟨M, hbound⟩ := hG.2.2.2
  have hmeas : Measurable G := hL.continuous.measurable
  let : IsFiniteMeasure (equilibriumLaw p d) :=
    THW078.finite_measure_of_positive_tilt_moment (equilibriumLaw p d) G M hbound hpos
  have hne : equilibriumLaw p d ≠ 0 := by
    intro hz
    simp only [tiltMoment, hz, integral_zero_measure, lt_self_iff_false] at hpos
  let : NeZero (equilibriumLaw p d) := ⟨hne⟩
  obtain ⟨F, hFbound, hFsym, hFlim⟩ := bounded_symmetric_simple_approximation G
    hmeas hG.2.1 (le_max_right M 0) (fun X => (hbound X).trans (le_max_left M 0))
  refine ⟨F, ⟨max M 0, hFbound⟩, ?_, hFlim, ?_⟩
  · intro n
    obtain ⟨hi, hj⟩ := THW078.bounded_tilt_integrable (equilibriumLaw p d)
      (F n) (F n).measurable (max M 0) (hFbound n)
    exact ⟨hFsym n, hi, hj, integral_exp_pos hi⟩
  · exact THW078.classical_tilt_cost_tendsto (equilibriumLaw p d)
      (fun n => F n) G (fun n => (F n).measurable) (max M 0) hFbound hFlim hpos

end SFLean.Full.W.ACAL44
