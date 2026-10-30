module

public import SFLean.W.FOX012.Geometry
public import SFLean.W.PATH006.AreaGeometry

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.FOX012
open SFLean.Full.Operators SFLean.Full.Operators.Fix
open SFLean.Full.Defs

theorem rotationPhase_norm (A B ω : ℝ) :
    ‖rotationPhase A B ω‖ = Real.exp (ω ^ 2 / 4 * B) := by
  simp only [rotationPhase, Complex.norm_exp, Complex.add_re, Complex.neg_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    mul_zero, zero_mul, sub_zero, neg_zero, zero_add]

theorem measurable_containerPhaseIntegrand (N : ℕ) (T : Temperature) (n center : R3)
    (σ : Equiv.Perm (Fin N)) (ω : ℝ) :
    Measurable (containerPhaseIntegrand N T n center σ ω) := by
  have ha : Measurable (projectedArea N n center) :=
    measurable_const.inner (PATH006.measurable_area PATH007.AreaBorelStatement_holds N center)
  have ht : Measurable (fun x : Paths.ContainerPath N =>
      ((⟨σ, σ.bijective⟩ : Paths.PermCode N), x)) := measurable_const.prodMk measurable_id
  have hA := ha.comp ht
  have hB := (measurable_radiusTime N T n center).comp ht
  unfold containerPhaseIntegrand rotationPhase
  fun_prop

set_option maxHeartbeats 800000 in
theorem measurable_containerPhaseKernel (N : ℕ) (U : Set R3) (a : ℝ)
    (T : Temperature) (hU : IsOpen U) (n center : R3) (ω : ℝ) :
    Measurable (fun p : Ambient N × Ambient N =>
      containerPhaseKernel N U a T n center ω p.1 p.2) := by
  unfold containerPhaseKernel
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro σ _
  have hS := (PATH013.DomainMeasurableStatement_holds.2 N unitLength a U hU).2.measurableSet
  have h := measurable_killed_bridge_integral N (duration T) _ hS
    (containerPhaseIntegrand N T n center σ ω)
    (measurable_containerPhaseIntegrand N T n center σ ω)
  have hc : Measurable (configurationStart (N := N)) := by
    unfold configurationStart position
    fun_prop
  have hp : Measurable (fun p : Ambient N × Ambient N =>
      (configurationStart p.1, fun i => configurationStart p.2 (σ i))) :=
    (hc.comp measurable_fst).prodMk (Measurable.of_eval fun i =>
      (measurable_pi_apply (σ i)).comp (hc.comp measurable_snd))
  simpa only [containerPhaseBridge, Function.comp_def] using h.comp hp

theorem containerPhaseKernel_norm_le (N : ℕ) (U : Set R3) (a : ℝ)
    (T : Temperature) (hopen : IsOpen U) (n center : R3) (hn : ‖n‖ = 1)
    (ω R : ℝ) (hR : 0 ≤ R) (hU : ∀ x ∈ U, ‖x - center‖ ≤ R) (X Y : Ambient N) :
    ‖containerPhaseKernel N U a T n center ω X Y‖ ≤
      Real.exp (ω ^ 2 / 4 * (T.val⁻¹ * (N : ℝ) * R ^ 2)) *
        (Paths.endpointWeight N (duration T) 0 0).toReal := by
  let C := Real.exp (ω ^ 2 / 4 * (T.val⁻¹ * (N : ℝ) * R ^ 2))
  let W := (Paths.endpointWeight N (duration T) 0 0).toReal
  have hc : 0 ≤ C := (Real.exp_pos _).le
  have hi (σ : Equiv.Perm (Fin N)) :
      ‖∫ x, containerPhaseIntegrand N T n center σ ω x
        ∂containerPhaseBridge N U a T X Y σ‖ ≤ C * W := by
    let : IsFiniteMeasure (containerPhaseBridge N U a T X Y σ) :=
      containerPhaseBridge_finite N U a T X Y σ
    have hS := (PATH013.DomainMeasurableStatement_holds.2 N unitLength a U hopen).2.measurableSet
    have hbound : ∀ᵐ x ∂containerPhaseBridge N U a T X Y σ,
        ‖containerPhaseIntegrand N T n center σ ω x‖ ≤ C := by
      filter_upwards [ae_restrict_mem hS] with x hx
      rw [containerPhaseIntegrand, rotationPhase_norm]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (radiusTime_le N U a T n center hn R hR hU _ hx) (by positivity))
    apply (norm_integral_le_of_norm_le_const hbound).trans
    apply mul_le_mul_of_nonneg_left _ hc
    apply ENNReal.toReal_mono (PATH005.endpoint_weight_ne_top _ _ _ _)
    simpa [containerPhaseBridge, Measure.real, Measure.restrict_apply_univ] using
      PATH005.euclidean_bridge_le N (duration T) (configurationStart X)
        (fun i => configurationStart Y (σ i)) (Paths.containerSurvives N unitLength a U)
  calc
    ‖containerPhaseKernel N U a T n center ω X Y‖ =
        ‖(N.factorial : ℂ)⁻¹‖ * ‖∑ σ : Equiv.Perm (Fin N),
          ∫ x, containerPhaseIntegrand N T n center σ ω x
            ∂containerPhaseBridge N U a T X Y σ‖ := norm_mul _ _
    _ ≤ ‖(N.factorial : ℂ)⁻¹‖ * ∑ σ : Equiv.Perm (Fin N),
        ‖∫ x, containerPhaseIntegrand N T n center σ ω x
          ∂containerPhaseBridge N U a T X Y σ‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
    _ ≤ ‖(N.factorial : ℂ)⁻¹‖ * ∑ _σ : Equiv.Perm (Fin N), C * W :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hi σ) (norm_nonneg _)
    _ = C * W := by
      simp [norm_inv, Fintype.card_perm, Nat.factorial_ne_zero, ← mul_assoc]

theorem containerPhaseKernel_diagonal_integrable (N : ℕ) (U : Set R3) (a : ℝ)
    (T : Temperature) (hopen : IsOpen U) (hb : Bornology.IsBounded U)
    (n center : R3) (hn : ‖n‖ = 1) (ω : ℝ) :
    Integrable (fun X => containerPhaseKernel N U a T n center ω X X) (ambientLaw N) := by
  have hm := (measurable_containerPhaseKernel N U a T hopen n center ω).comp
    (measurable_id.prodMk measurable_id)
  obtain ⟨R₀, hR₀⟩ := hb.exists_norm_le
  let R := max (R₀ + ‖center‖) 0
  have hR : 0 ≤ R := le_max_right _ _
  have hU : ∀ x ∈ U, ‖x - center‖ ≤ R := by
    intro x hx
    calc
      ‖x - center‖ ≤ ‖x‖ + ‖center‖ := norm_sub_le _ _
      _ ≤ R₀ + ‖center‖ := by linarith [hR₀ x hx]
      _ ≤ R := le_max_left _ _
  have hi : IntegrableOn (fun X => containerPhaseKernel N U a T n center ω X X)
      (containerAllowed N U a) (ambientLaw N) :=
    Measure.integrableOn_of_bounded (containerAllowed_measure_ne_top N U a hb)
      hm.aestronglyMeasurable (ae_of_all _ fun X =>
        containerPhaseKernel_norm_le N U a T hopen n center hn ω R hR hU X X)
  exact (integrableOn_iff_integrable_of_support_subset (fun X hX => by
    by_contra hnot
    exact hX (containerPhaseKernel_eq_zero N U a T n center ω X X hnot))).mp hi

end SFLean.Full.W.FOX012
