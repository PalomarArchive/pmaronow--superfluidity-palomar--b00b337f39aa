module

public import SFLean.W.AMM.Field

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Classical MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.AMM30
open SFLean.Full.Thermal.Slab
open SFLean.Full.Defs.Paths (R3 Time Start)

theorem continuous_clampTime : Continuous clampTime := by
  unfold clampTime
  fun_prop

theorem potential_integrable (g : Geometry) (W : R3 → ℝ) (hW : boundedField g W)
    {N : ℕ} (x : Path N) :
    Integrable (fun u : ℝ => ∑ i, W (x (clampTime u) i)) timeLaw := by
  let : IsProbabilityMeasure timeLaw := SFLean.Full.W.AMM.timeLaw_probability
  have hm : Measurable (fun u : ℝ => ∑ i, W (x (clampTime u) i)) :=
    Finset.measurable_sum _ (fun i _ => hW.1.comp (by unfold clampTime; fun_prop))
  apply Integrable.of_bound hm.aestronglyMeasurable (N : ℝ)
  filter_upwards [] with u
  rw [Real.norm_eq_abs, abs_of_nonneg
    (Finset.sum_nonneg (fun i _ => (hW.2.1 (x (clampTime u) i)).1))]
  calc
    _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum (fun i _ => (hW.2.1 _).2)
    _ = _ := by simp

theorem timePotential_eq_integral (g : Geometry) (W : R3 → ℝ) (hW : boundedField g W)
    {N : ℕ} (x : Path N) :
    timePotential W x = ∫ u, ∑ i, W (x (clampTime u) i) ∂timeLaw := by
  simp only [timePotential, potential_integrable g W hW x, ite_true]

theorem measurable_timePotential (g : Geometry) (W : R3 → ℝ) (hW : boundedField g W)
    (N : ℕ) : Measurable (fun x : Path N => timePotential W x) := by
  let : IsProbabilityMeasure timeLaw := SFLean.Full.W.AMM.timeLaw_probability
  have hm : Measurable (fun p : Path N × ℝ => ∑ i, W (p.1 (clampTime p.2) i)) :=
    Finset.measurable_sum _ (fun i _ => hW.1.comp (by
      apply Continuous.measurable
      unfold clampTime
      fun_prop))
  simp_rw [timePotential_eq_integral g W hW]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem timePotential_assemble (g : Geometry) (W : R3 → ℝ) (hW : boundedField g W)
    (N : ℕ) (w : Fin N → Path 1) :
    timePotential W (SFLean.Full.W.F2SAN005.assemblePaths N w) = ∑ i, timePotential W (w i) := by
  rw [timePotential_eq_integral g W hW]
  change (∫ u, ∑ i, W (w i (clampTime u) 0) ∂timeLaw) = _
  have hi (i : Fin N) : Integrable (fun u : ℝ => W (w i (clampTime u) 0)) timeLaw := by
    simpa using potential_integrable g W hW (w i)
  rw [integral_finset_sum _ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [timePotential_eq_integral g W hW]
  simp

def pathFieldWeight (W : R3 → ℝ) (u : ℝ) {N : ℕ} (x : Path N) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (u*timePotential W x))

theorem measurable_pathFieldWeight (g : Geometry) (W : R3 → ℝ) (hW : boundedField g W)
    (N : ℕ) (u : ℝ) : Measurable (pathFieldWeight W u (N := N)) :=
  ((measurable_timePotential g W hW N).const_mul u).exp.ennreal_ofReal

theorem pathFieldWeight_assemble (g : Geometry) (W : R3 → ℝ) (hW : boundedField g W)
    (N : ℕ) (u : ℝ) (w : Fin N → Path 1) :
    pathFieldWeight W u (SFLean.Full.W.F2SAN005.assemblePaths N w) =
      ∏ i, pathFieldWeight W u (w i) := by
  unfold pathFieldWeight
  rw [timePotential_assemble g W hW, Finset.mul_sum, Real.exp_sum]
  exact ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)

theorem measurable_fieldKernel (g : Geometry) (hg : IsOpen (physicalRegion g))
    (W : R3 → ℝ) (hW : boundedField g W) (N : ℕ) (r u : ℝ) :
    Measurable (fun p : Start N × Start N => fieldKernel g N r u W p.1 p.2) := by
  let F : Path N → ℝ≥0∞ := (survival g N r).indicator
    (fun x => ENNReal.ofReal (Real.exp (u*timePotential W x)))
  have hF : Measurable F :=
    (((measurable_timePotential g W hW N).const_mul u).exp.ennreal_ofReal).indicator
      (SFLean.Full.W.F2SAN006.survival_open g N r hg).measurableSet
  have he : (fun p : Start N × Start N => fieldKernel g N r u W p.1 p.2) =
      (fun p => ∫⁻ x, F x ∂freeBridge g N u p.1 p.2) := by
    funext p
    exact (lintegral_indicator
      (SFLean.Full.W.F2SAN006.survival_open g N r hg).measurableSet _).symm
  rw [he]
  exact (Measure.measurable_lintegral hF).comp (SFLean.Full.W.F2SAN006.measurable_freeBridge g N u)

theorem measurable_auxiliaryFieldKernel (g : Geometry) (A : Finset Site) (n : ℕ)
    (W : R3 → ℝ) (hW : boundedField g W) (u : ℝ) :
    Measurable (fun p : R3 × R3 => auxiliaryFieldKernel g A n u W p.1 p.2) := by
  let S : Set (Path 1) := {w | ∀ a : Time, w a 0 ∈ neighborhood g A n}
  have hS : MeasurableSet S := by
    apply IsOpen.measurableSet
    simpa only [preimage_ofPred_eq, range_subset_iff, S, particle, ContinuousMap.coe_mk] using
      (ContinuousMap.isOpen_setOfPred_range_subset
        (SFLean.Full.W.F2SAN005.neighborhood_open g A n)).preimage
          (SFLean.Full.W.F2SAN005.continuous_particle 1 0)
  let F : Path 1 → ℝ≥0∞ := S.indicator
    (fun x => ENNReal.ofReal (Real.exp (u*timePotential W x)))
  have hF : Measurable F :=
    (((measurable_timePotential g W hW 1).const_mul u).exp.ennreal_ofReal).indicator hS
  have he : (fun p : R3 × R3 => auxiliaryFieldKernel g A n u W p.1 p.2) =
      (fun p => ∫⁻ x, F x ∂freeBridge g 1 (3*u) (fun _ => p.1) (fun _ => p.2)) := by
    funext p
    exact (lintegral_indicator hS _).symm
  rw [he]
  have hm : Measurable (fun p : R3 × R3 => ((fun _ : Fin 1 => p.1), (fun _ : Fin 1 => p.2))) := by
    fun_prop
  exact (Measure.measurable_lintegral hF).comp
    ((SFLean.Full.W.F2SAN006.measurable_freeBridge g 1 (3*u)).comp
      (f := fun p : R3 × R3 => ((fun _ : Fin 1 => p.1), (fun _ : Fin 1 => p.2))) hm)

end SFLean.Full.W.AMM30
