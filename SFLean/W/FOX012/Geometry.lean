module

public import SFLean.W.FOX012.Kernel
public import SFLean.W.PATH004.EndpointBound
public import SFLean.W.PATH005.Geometry
public import SFLean.W.PATH013.Domains
public import SFLean.Full.Defs.Paths.OAIBridge
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.FOX012
open SFLean.Full.Operators SFLean.Full.Operators.Fix
open SFLean.Full.Defs

theorem timeLaw_probability : IsProbabilityMeasure timeLaw := by
  constructor
  rw [timeLaw, Measure.map_apply (by unfold clampTime; fun_prop) MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ]
  change (stdOrthonormalBasis ℝ ℝ).toBasis.addHaar (Icc (0 : ℝ) 1) = 1
  rw [(stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume]
  norm_num

theorem continuous_radiusIntegrand (N : ℕ) (n center : R3) :
    Continuous (fun p : Paths.ContainerSample N × Paths.Time =>
      radiusIntegrand N n center p.1 p.2) := by
  unfold radiusIntegrand cross3
  simp only [cross_apply]
  fun_prop

theorem measurable_radiusTime (N : ℕ) (T : Temperature) (n center : R3) :
    Measurable (radiusTime N T n center) := by
  let : IsProbabilityMeasure timeLaw := timeLaw_probability
  exact measurable_const.mul
    ((continuous_radiusIntegrand N n center).measurable.stronglyMeasurable
      |>.integral_prod_right' (ν := timeLaw)).measurable

theorem radiusTime_nonneg (N : ℕ) (T : Temperature) (n center : R3)
    (s : Paths.ContainerSample N) : 0 ≤ radiusTime N T n center s := by
  apply mul_nonneg (inv_nonneg.mpr T.property.le)
  exact integral_nonneg fun t => Finset.sum_nonneg fun i _ => sq_nonneg _

theorem radiusTime_le (N : ℕ) (U : Set R3) (a : ℝ) (T : Temperature)
    (n center : R3) (hn : ‖n‖ = 1) (R : ℝ) (_hR : 0 ≤ R)
    (hU : ∀ x ∈ U, ‖x - center‖ ≤ R) (s : Paths.ContainerSample N)
    (hs : s.2 ∈ Paths.containerSurvives N unitLength a U) :
    radiusTime N T n center s ≤ T.val⁻¹ * (N : ℝ) * R ^ 2 := by
  let : IsProbabilityMeasure timeLaw := timeLaw_probability
  have hbound (t : Paths.Time) : ‖radiusIntegrand N n center s t‖ ≤ (N : ℝ) * R ^ 2 := by
    unfold radiusIntegrand
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    calc
      ∑ i : Fin N, ‖cross3 n (s.2 t i - center)‖ ^ 2 ≤ ∑ _i : Fin N, R ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hi : s.2 t i ∈ U := by
          simpa [Paths.dilatedContainer, unitLength] using (hs t).1 i
        have hc : ‖cross3 n (s.2 t i - center)‖ ≤ R := by
          calc
            _ ≤ ‖n‖ * ‖s.2 t i - center‖ := PATH004.norm_cross3_le _ _
            _ ≤ R := by simpa [hn] using hU _ hi
        exact pow_le_pow_left₀ (norm_nonneg _) hc 2
      _ = _ := by simp
  have hint := norm_integral_le_of_norm_le_const (μ := timeLaw) (ae_of_all _ hbound)
  have hi : (∫ t, radiusIntegrand N n center s t ∂timeLaw) ≤ (N : ℝ) * R ^ 2 := by
    exact (le_abs_self _).trans (by simpa using hint)
  exact (mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr T.property.le)).trans_eq (by ring)

theorem configurationStart_mem_iff (N : ℕ) (U : Set R3) (a : ℝ) (X : Ambient N) :
    configurationStart X ∈ Paths.containerAllowed N unitLength a U ↔
      X ∈ containerAllowed N U a := by
  simp [Paths.containerAllowed, containerAllowed, Paths.dilatedContainer, unitLength,
    configurationStart, dist_eq_norm]

theorem containerAllowed_bounded (N : ℕ) (U : Set R3) (a : ℝ)
    (hU : Bornology.IsBounded U) : Bornology.IsBounded (containerAllowed N U a) := by
  let F : Paths.Start N → Ambient N := fun X => WithLp.toLp 2 (fun p => X p.1 p.2)
  have hF : Continuous F := by unfold F; fun_prop
  have hc := Metric.isCompact_of_isClosed_isBounded isClosed_closure
    (PATH005.container_allowed_bounded N unitLength a U hU).closure
  apply (hc.image hF).isBounded.subset
  intro X hX
  refine ⟨configurationStart X, subset_closure ((configurationStart_mem_iff N U a X).2 hX), ?_⟩
  rfl

theorem containerAllowed_measure_ne_top (N : ℕ) (U : Set R3) (a : ℝ)
    (hU : Bornology.IsBounded U) : ambientLaw N (containerAllowed N U a) ≠ ⊤ := by
  let : IsFiniteMeasureOnCompacts (ambientLaw N) := by unfold ambientLaw; infer_instance
  exact (containerAllowed_bounded N U a hU).measure_lt_top.ne

theorem containerPhaseBridge_eq_zero (N : ℕ) (U : Set R3) (a : ℝ) (T : Temperature)
    (X Y : Ambient N) (σ : Equiv.Perm (Fin N)) (hX : X ∉ containerAllowed N U a) :
    containerPhaseBridge N U a T X Y σ = 0 := by
  have he := (Paths.OAIBridge.euclidean_endpoint N (duration T)
    (configurationStart X) (fun i => configurationStart Y (σ i))).2
  have hzero : Paths.normalizedEuclideanBridge N (duration T)
      (configurationStart X) (fun i => configurationStart Y (σ i))
      (Paths.containerSurvives N unitLength a U) = 0 := by
    apply measure_mono_null (t := {x : Paths.ContainerPath N | x Paths.zeroTime ≠ configurationStart X})
    · intro x hx heq
      apply hX
      exact (configurationStart_mem_iff N U a X).1 (heq ▸ hx Paths.zeroTime)
    · exact ae_iff.1 (he.mono fun x hx => hx.1)
  apply Measure.restrict_eq_zero.mpr
  simp [Paths.euclideanBridge, hzero]

theorem containerPhaseKernel_eq_zero (N : ℕ) (U : Set R3) (a : ℝ) (T : Temperature)
    (n center : R3) (ω : ℝ) (X Y : Ambient N) (hX : X ∉ containerAllowed N U a) :
    containerPhaseKernel N U a T n center ω X Y = 0 := by
  simp [containerPhaseKernel, containerPhaseBridge_eq_zero N U a T X Y _ hX]

end SFLean.Full.W.FOX012
