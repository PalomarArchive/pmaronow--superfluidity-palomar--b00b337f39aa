module

public import SFLean.Full.ThermalLocal.TrialCorrespondence

@[expose] public section

/-! Integrability of the numerical constant and measurable literal trial events. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace SFLean.Full.ThermalLocal
open SFLean.Full.Defs.Paths

theorem coordinatePaths_measurable : Measurable (OAIBridge.coordinatePaths 1) := by
  apply Measurable.of_eval
  intro d
  exact measurable_wienerPath.comp (measurable_pi_apply d)

theorem cubic_mean_integrable : CubicMeanIntegrableStatement := by
  let F : OAI.HardSphere.CoordinatePaths 1 → ℝ :=
    fun w => (1+12*OAI.HardSphere.PathCutoff.noiseSize w)^3
  have hF : Continuous F := by
    exact (continuous_const.add (continuous_const.mul
      OAI.HardSphere.PathCutoff.noiseSize_continuous)).pow 3
  have hi : Integrable F ((independentNoise 1).map (OAIBridge.coordinatePaths 1)) := by
    rw [OAIBridge.coordinate_wiener_correspondence 1]
    exact OAI.HardSphere.PathCutoff.integrable_cubicNoise
  exact (integrable_map_measure hF.aestronglyMeasurable coordinatePaths_measurable.aemeasurable).mp hi

theorem mean_cost_correspondence : MeanCostCorrespondenceStatement := by
  let F : OAI.HardSphere.CoordinatePaths 1 → ℝ :=
    fun w => (1+12*OAI.HardSphere.PathCutoff.noiseSize w)^3
  have hF : Continuous F :=
    (continuous_const.add (continuous_const.mul OAI.HardSphere.PathCutoff.noiseSize_continuous)).pow 3
  have he := integral_map (μ := independentNoise 1)
    coordinatePaths_measurable.aemeasurable hF.aestronglyMeasurable
  rw [OAIBridge.coordinate_wiener_correspondence 1] at he
  change (Real.exp 1-1)*cubicWienerMean =
    (Real.exp 1-1)*OAI.HardSphere.PathCutoff.cubicMean
  congr 1
  exact he.symm

theorem regularityThreshold_eq : regularityThreshold = 64*(OAI.HardSphere.PathCutoff.meanCost+1) := by
  rw [regularityThreshold, mean_cost_correspondence]

theorem target_cells : TargetCellsStatement := by
  intro c j
  have hm : MeasurableSet (targetCell c j) := by
    simp only [targetCell, Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro k
    exact measurableSet_Ico.preimage ((measurable_pi_apply k).sub measurable_const)
  refine ⟨hm,?_,?_⟩
  · rw [coordinateLebesgue_eq]
    have he : targetCell c j = Set.pi univ
        (fun k => Ico (c k+targetOffset j k-1/2) (c k+targetOffset j k+1/2)) := by
      ext u
      simp only [targetCell, mem_ofPred_eq, mem_pi, mem_univ, true_implies, mem_Ico]
      apply forall_congr'
      intro k
      constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
    rw [he, Real.volume_pi_Ico]
    have hd (k : Fin 3) :
        (c k+targetOffset j k+1/2)-(c k+targetOffset j k-1/2) = 1 := by ring
    simp only [hd, ENNReal.ofReal_one, Finset.prod_const_one]
  · intro u hu
    have hoff (k : Fin 3) : |targetOffset j k| ≤ 1 := by
      fin_cases j <;> fin_cases k <;> norm_num [targetOffset, Pi.single_apply]
    have hb (k : Fin 3) : |u k-c k| ≤ 3/2 := by
      have h := hu k
      have ho := abs_le.mp (hoff k)
      exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [euclidean_norm_eq]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num,?_⟩
    calc
      _ ≤ ∑ _k : Fin 3, (9/4:ℝ) := Finset.sum_le_sum (fun k _ => by
        have h := sq_le_sq₀ (abs_nonneg (u k-c k)) (by norm_num : (0:ℝ) ≤ 3/2)
        have h' := h.mpr (hb k)
        norm_num [Pi.sub_apply, sq_abs] at h' ⊢
        exact h')
      _ ≤ 3^2 := by norm_num

@[fun_prop] theorem euclideanCurve_continuous : Continuous euclideanCurve := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Curve × Time => euclideanPoint (p.1 p.2))
  unfold euclideanPoint
  fun_prop

@[fun_prop] theorem meshLift_continuous {q : ℕ} (j : Fin q) : Continuous (meshLift j) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : C(Time, R3) × Time => p.1 (meshTime j p.2))
  unfold meshTime
  fun_prop

@[fun_prop] theorem euclideanDiameter_continuous (a b : Time) :
    Continuous (euclideanDiameter a b) := by
  apply Continuous.norm
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : C(Time, R3) × (Time × Time) => Real.sqrt
    (∑ j : Fin 3, (p.1 (interval a b p.2.1) j-p.1 (interval a b p.2.2) j)^2))
  unfold interval
  fun_prop

theorem regularLift_closed (p : Parameters) : IsClosed {z : C(Time, R3) | regularLift p z} := by
  have hm : IsClosed {z : C(Time, R3) | ∀ j : Fin (meshCount p),
      euclideanDiameter zeroTime oneTime (meshLift j z) / radius p ≤ oscillationBound p} := by
    simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro j
    exact isClosed_le (by fun_prop) continuous_const
  have ha : IsClosed {z : C(Time, R3) | (meshCount p : ℝ)⁻¹ * ∑ j : Fin (meshCount p),
      (1+euclideanDiameter zeroTime oneTime (meshLift j z) / radius p)^3 ≤ p.Creg} :=
    isClosed_le (by fun_prop) continuous_const
  have he0 : IsClosed {z : C(Time, R3) |
      euclideanDiameter zeroTime (endpointTime p) z ≤ endpointScale p} :=
    isClosed_le (by fun_prop) continuous_const
  have he1 : IsClosed {z : C(Time, R3) |
      euclideanDiameter (reverse (endpointTime p)) oneTime z ≤ endpointScale p} :=
    isClosed_le (by fun_prop) continuous_const
  exact hm.inter (ha.inter (he0.inter he1))

theorem trial_cutoff_measurable : TrialCutoffMeasurableStatement := by
  intro p c
  have hc : IsClosed {f : Curve | ∀ s : Time, ‖euclideanPoint (f s-c)‖ ≤ 10} := by
    simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro s
    exact isClosed_le (by unfold euclideanPoint; fun_prop) continuous_const
  exact ((regularLift_closed p).preimage euclideanCurve_continuous).measurableSet.inter hc.measurableSet

theorem success_measurable : SuccessMeasurableStatement := by
  intro N L p c x i
  have hj (j : Fin N) : MeasurableSet (collision L p x j) :=
    (OAI.HardSphere.Bridge.trialCollision_closed (radius p) (OAI.HardSphere.onePathAt j x)).measurableSet
  have hall : MeasurableSet {f : Curve | ∀ j, j ≠ i → f ∉ collision L p x j} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ => (hj j).compl))
  exact (trial_cutoff_measurable p c).inter hall

end SFLean.Full.ThermalLocal
