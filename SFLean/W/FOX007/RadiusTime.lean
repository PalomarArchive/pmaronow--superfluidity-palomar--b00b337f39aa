module

public import SFLean.Full.Operators.Fix.PathSplits
public import SFLean.W.PATH013.Domains
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

noncomputable section
open MeasureTheory Set
open SFLean.Full.Defs SFLean.Full.Operators SFLean.Full.Operators.Fix
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.FOX007

theorem continuous_clampTime : Continuous clampTime := by
  unfold clampTime
  fun_prop

theorem timeLaw_mass : timeLaw univ = 1 := by
  rw [timeLaw, Measure.map_apply continuous_clampTime.measurable MeasurableSet.univ]
  simp [realLebesgue, (stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume]

theorem continuous_cross3 (n : R3) : Continuous (fun x : R3 => cross3 n x) := by
  unfold cross3 crossProduct
  fun_prop

theorem cross3_sq_le (n x : R3) (hn : ‖n‖ = 1) : ‖cross3 n x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have hid : ‖cross3 n x‖ ^ 2 = ‖n‖ ^ 2 * ‖x‖ ^ 2 -
      (∑ i : Fin 3, n i * x i) ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, cross3, crossProduct, Fin.sum_univ_succ]
    ring
  rw [hn] at hid
  nlinarith [sq_nonneg (∑ i : Fin 3, n i * x i)]

theorem continuous_radiusIntegrand (N : ℕ) (n center : R3) :
    Continuous (fun z : Paths.ContainerSample N × Paths.Time =>
      radiusIntegrand N n center z.1 z.2) := by
  unfold radiusIntegrand
  apply continuous_finsetSum
  intro i hi
  apply Continuous.pow
  apply Continuous.norm
  apply (continuous_cross3 n).comp
  fun_prop

theorem integrable_radiusIntegrand (N : ℕ) (n center : R3)
    (s : Paths.ContainerSample N) : Integrable (radiusIntegrand N n center s) timeLaw := by
  let : IsProbabilityMeasure timeLaw := ⟨timeLaw_mass⟩
  have hc : Continuous (radiusIntegrand N n center s) := by
    unfold radiusIntegrand
    apply continuous_finsetSum
    intro i hi
    apply Continuous.pow
    apply Continuous.norm
    apply (continuous_cross3 n).comp
    exact ((continuous_apply i).comp s.2.continuous).sub continuous_const
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem measurable_radiusTime (N : ℕ) (T : Temperature) (n center : R3) :
    Measurable (radiusTime N T n center) := by
  let : IsProbabilityMeasure timeLaw := ⟨timeLaw_mass⟩
  exact measurable_const.mul
    (continuous_radiusIntegrand N n center).stronglyMeasurable.integral_prod_right.measurable

theorem ae_container_survives (N : ℕ) (U : Set R3) (a : ℝ) (T : Temperature)
    (hU : IsOpen U) :
    ∀ᵐ s ∂containerLoopLaw N U a T,
      s.2 ∈ Paths.containerSurvives N unitLength a U := by
  have hm : MeasurableSet {s : Paths.ContainerSample N |
      s.2 ∈ Paths.containerSurvives N unitLength a U} :=
    ((SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2 N unitLength a U hU).2).measurableSet
      |>.preimage measurable_snd
  exact Measure.ae_smul_measure (ae_restrict_mem hm) _

theorem radiusTime_nonneg (N : ℕ) (T : Temperature) (n center : R3)
    (s : Paths.ContainerSample N) : 0 ≤ radiusTime N T n center s := by
  apply mul_nonneg (inv_nonneg.mpr T.property.le)
  apply integral_nonneg
  intro t
  exact Finset.sum_nonneg fun i hi => sq_nonneg _

theorem radiusTime_le_of_survives (N : ℕ) (T : Temperature) (n center : R3)
    (hn : ‖n‖ = 1) (U : Set R3) (a R : ℝ) (hR : 0 ≤ R)
    (hUR : ∀ x ∈ U, ‖x - center‖ ≤ R) (s : Paths.ContainerSample N)
    (hs : s.2 ∈ Paths.containerSurvives N unitLength a U) :
    radiusTime N T n center s ≤ T.val⁻¹ * (N : ℝ) * R ^ 2 := by
  let : IsProbabilityMeasure timeLaw := ⟨timeLaw_mass⟩
  have hpoint : ∀ t, radiusIntegrand N n center s t ≤ (N : ℝ) * R ^ 2 := by
    intro t
    calc
      radiusIntegrand N n center s t ≤ ∑ i : Fin N, R ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hmem : s.2 t i ∈ U := by
          simpa [Paths.dilatedContainer, unitLength] using (hs t).1 i
        exact (cross3_sq_le n (s.2 t i - center) hn).trans
          ((sq_le_sq₀ (norm_nonneg _) hR).mpr (hUR _ hmem))
      _ = (N : ℝ) * R ^ 2 := by simp
  have hint : (∫ t, radiusIntegrand N n center s t ∂timeLaw) ≤ (N : ℝ) * R ^ 2 := by
    simpa using integral_mono (integrable_radiusIntegrand N n center s)
      (integrable_const ((N : ℝ) * R ^ 2)) hpoint
  simpa [radiusTime, mul_assoc] using
    mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr T.property.le)

theorem ContainerRadiusTimeBoundStatementV2_holds :
    SFLean.Full.Operators.Fix.ContainerRadiusTimeBoundStatementV2 := by
  intro N hN U a T hU hb ha hne n center hn
  refine ⟨integrable_radiusIntegrand N n center, measurable_radiusTime N T n center, ?_⟩
  intro R hR hUR
  filter_upwards [ae_container_survives N U a T hU] with s hs
  exact ⟨radiusTime_nonneg N T n center s,
    radiusTime_le_of_survives N T n center hn U a R hR hUR s hs⟩

end SFLean.Full.W.FOX007
