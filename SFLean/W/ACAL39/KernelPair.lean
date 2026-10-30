module

public import SFLean.W.ACAL39.TiltOperator

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace SFLean.Full.W.ACAL39

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem halfKernel_measurable {g : Geometry} {j : ℕ} (ρ : State g j) :
    Measurable (fun Z : Config j × Config j => halfKernel ρ Z.1 Z.2) := by
  apply Measurable.tsum
  intro k
  exact (measurable_const.mul
    ((Lp.stronglyMeasurable (ρ.vector k).1).measurable.comp measurable_fst)).mul
      (continuous_star.measurable.comp
        ((Lp.stronglyMeasurable (ρ.vector k).1).measurable.comp measurable_snd))

def sandwichKernel {g : Geometry} {j : ℕ} (ρ : State g j) (G : Config j → ℝ)
    (X Y : Config j) : ℂ :=
  ∫ Z, halfKernel ρ X Z * (Real.exp (2 * G Z) : ℂ) * halfKernel ρ Z Y ∂configLaw g j

set_option maxHeartbeats 800000 in
theorem sandwichKernel_measurable {g : Geometry} {j : ℕ} (ρ : State g j)
    {G : Config j → ℝ} (hG : Measurable G) :
    Measurable (fun Z : Config j × Config j => sandwichKernel ρ G Z.1 Z.2) := by
  have := THX002.configLaw_sigmaFinite g j
  have h1 : Measurable (fun Z : (Config j × Config j) × Config j =>
      halfKernel ρ Z.1.1 Z.2) :=
    (halfKernel_measurable ρ).comp (measurable_fst.fst.prodMk measurable_snd)
  have h2 : Measurable (fun Z : (Config j × Config j) × Config j =>
      (Real.exp (2 * G Z.2) : ℂ)) :=
    (hG.const_mul 2).exp.complex_ofReal.comp measurable_snd
  have h3 : Measurable (fun Z : (Config j × Config j) × Config j =>
      halfKernel ρ Z.2 Z.1.2) :=
    (halfKernel_measurable ρ).comp (measurable_snd.prodMk measurable_fst.snd)
  unfold sandwichKernel
  exact ((h1.mul h2).mul h3).stronglyMeasurable.integral_prod_right'
    (ν := configLaw g j) |>.measurable

theorem companion_pair_integral {p : Parameters} {d : ThermalData p.geometry}
    {G : Config p.N → ℝ} (hG : multiplierValid p.geometry p.N G)
    {τ : State p.geometry p.N} (hτ : spectralStateValid τ)
    (hc : companionRelation p d G τ) (u v : Scalar p.geometry p.N) :
    statePair τ u v = ((tiltMoment p d G : ℂ)⁻¹) *
      ∫ Z : Config p.N × Config p.N, star (u Z.1) *
        sandwichKernel (gibbs p d p.N (fun _ => 0)) G Z.1 Z.2 * v Z.2
        ∂(configLaw p.geometry p.N).prod (configLaw p.geometry p.N) := by
  have := THX002.configLaw_sigmaFinite p.geometry p.N
  obtain ⟨L, hL⟩ := hG.2.2.1
  have he : ∀ᵐ Z ∂(configLaw p.geometry p.N).prod (configLaw p.geometry p.N),
      stateKernel τ Z.1 Z.2 =
        sandwichKernel (gibbs p d p.N (fun _ => 0)) G Z.1 Z.2 /
          (tiltMoment p d G : ℂ) := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (THX002.stateKernel_measurable τ)
      ((sandwichKernel_measurable _ hL.continuous.measurable).div_const _))).mpr
    filter_upwards [hc] with X hX
    filter_upwards [hX] with Y hY
    exact hY.2
  rw [THX002.statePair_kernel_integral hτ, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [he] with Z hZ
  rw [hZ]
  ring

end SFLean.Full.W.ACAL39
