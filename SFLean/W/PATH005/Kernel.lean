module

public import SFLean.Full.Defs.Paths.AreaNodes
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

/-! Endpoint measurability and uniform bridge mass estimates for container normalization. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.PATH005
open SFLean.Full.Defs.Paths

theorem measurable_parameter_map {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure B) [SFinite μ] (F : A × B → C) (hF : Measurable F) :
    Measurable (fun a => μ.map (fun b => F (a, b))) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  convert measurable_measure_prodMk_left (ν := μ) (hF hs) using 1
  funext a
  exact Measure.map_apply (hF.comp measurable_prodMk_left) hs

theorem normalized_bridge_probability (N : ℕ) (β : Duration) (X Y : Start N) :
    IsProbabilityMeasure (normalizedEuclideanBridge N β X Y) := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  let : IsProbabilityMeasure (independentNoise N) := by
    unfold independentNoise
    infer_instance
  unfold normalizedEuclideanBridge
  infer_instance

theorem measurable_joint_paths (N : ℕ) (β : Duration) :
    Measurable (fun p : (Start N × Start N) × (Direction N → Noise) =>
      euclideanPaths N β p.1.1 p.1.2 p.2) := by
  let F (p : (Start N × Start N) × (Direction N → C(Time, ℝ))) : ContainerPath N :=
    ⟨fun t i => WithLp.toLp 2 (fun c => p.1.1 i c + t.val * (p.1.2 i c - p.1.1 i c) +
      Real.sqrt (2 * β.val) * p.2 (i,c) t), by fun_prop⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ((Start N × Start N) ×
      (Direction N → C(Time, ℝ))) × Time =>
      fun i => WithLp.toLp 2 (fun c => p.1.1.1 i c + p.2.val *
        (p.1.1.2 i c - p.1.1.1 i c) + Real.sqrt (2 * β.val) * p.1.2 (i,c) p.2))
    fun_prop
  have hB : Measurable (fun p : (Start N × Start N) × (Direction N → Noise) =>
      (p.1, fun d : Direction N => bridge (p.2 d))) :=
    measurable_fst.prodMk (Measurable.of_eval fun d =>
      measurable_bridge.comp ((measurable_pi_apply d).comp measurable_snd))
  change Measurable (F ∘ (fun p : (Start N × Start N) × (Direction N → Noise) =>
    (p.1, fun d : Direction N => bridge (p.2 d))))
  exact hF.measurable.comp hB

theorem measurable_normalized_bridge (N : ℕ) (β : Duration) :
    Measurable (fun p : Start N × Start N => normalizedEuclideanBridge N β p.1 p.2) := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  let : IsProbabilityMeasure (independentNoise N) := by
    unfold independentNoise
    infer_instance
  exact measurable_parameter_map (independentNoise N) _ (measurable_joint_paths N β)

@[fun_prop] theorem continuous_heatDensity (β : Duration) : Continuous (heatDensity β) := by
  unfold heatDensity
  fun_prop

theorem measurable_endpoint_weight (N : ℕ) (β : Duration) :
    Measurable (fun p : Start N × Start N => endpointWeight N β p.1 p.2) := by
  unfold endpointWeight
  fun_prop (disch := continuity)

theorem measurable_euclidean_bridge (N : ℕ) (β : Duration) :
    Measurable (fun p : Start N × Start N => euclideanBridge N β p.1 p.2) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [euclideanBridge, Measure.smul_apply, smul_eq_mul]
  exact (measurable_endpoint_weight N β).mul
    ((Measure.measurable_coe hs).comp (measurable_normalized_bridge N β))

theorem measurable_container_kernel (N : ℕ) (β : Duration) (π : Equiv.Perm (Fin N)) :
    Measurable (fun X : Start N =>
      (euclideanBridge N β X (fun i => X (π i))).map
        (fun x => ((⟨π, π.bijective⟩ : PermCode N), x))) := by
  have htag : Measurable (fun x : ContainerPath N =>
      ((⟨π, π.bijective⟩ : PermCode N), x)) := measurable_const.prodMk measurable_id
  have hperm : Measurable (fun X : Start N => (X, fun i => X (π i))) :=
    measurable_id.prodMk (Measurable.of_eval fun i => measurable_pi_apply (π i))
  have hk := (measurable_euclidean_bridge N β).comp hperm
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [Measure.map_apply htag hs]
  have hresult := (Measure.measurable_coe (htag hs)).comp hk
  exact hresult

theorem heatDensity_pos (β : Duration) (d : R3) : 0 < heatDensity β d := by
  have hβ := β.property
  unfold heatDensity
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

theorem heatDensity_le_zero (β : Duration) (d : R3) :
    heatDensity β d ≤ heatDensity β 0 := by
  have hβ := β.property
  simp only [heatDensity, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, neg_zero, zero_div, Real.exp_zero, mul_one]
  apply mul_le_of_le_one_right (le_of_lt (Real.rpow_pos_of_pos (by positivity) _))
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

theorem endpoint_weight_pos (N : ℕ) (β : Duration) (X Y : Start N) :
    0 < endpointWeight N β X Y := by
  unfold endpointWeight
  apply pos_iff_ne_zero.mpr
  exact Finset.prod_ne_zero_iff.mpr
    (fun i _ => (ENNReal.ofReal_pos.mpr (heatDensity_pos β (Y i - X i))).ne')

theorem endpoint_weight_ne_top (N : ℕ) (β : Duration) (X Y : Start N) :
    endpointWeight N β X Y ≠ ⊤ := by
  unfold endpointWeight
  exact ENNReal.prod_ne_top (fun i _ => ENNReal.ofReal_ne_top)

theorem endpoint_weight_le (N : ℕ) (β : Duration) (X Y : Start N) :
    endpointWeight N β X Y ≤ endpointWeight N β 0 0 := by
  unfold endpointWeight
  apply Finset.prod_le_prod
  intro i _
  exact ENNReal.ofReal_le_ofReal (by simpa using heatDensity_le_zero β (Y i - X i))

theorem euclidean_bridge_univ (N : ℕ) (β : Duration) (X Y : Start N) :
    euclideanBridge N β X Y univ = endpointWeight N β X Y := by
  let := normalized_bridge_probability N β X Y
  simp [euclideanBridge]

theorem euclidean_bridge_le (N : ℕ) (β : Duration) (X Y : Start N)
    (s : Set (ContainerPath N)) :
    euclideanBridge N β X Y s ≤ endpointWeight N β 0 0 := by
  calc
    euclideanBridge N β X Y s ≤ euclideanBridge N β X Y univ := measure_mono (subset_univ _)
    _ = endpointWeight N β X Y := euclidean_bridge_univ N β X Y
    _ ≤ endpointWeight N β 0 0 := endpoint_weight_le N β X Y

end SFLean.Full.W.PATH005
