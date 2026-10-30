module

public import SFLean.Full.Cycles.ProductNodes
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.CYW005
open SFLean.Full.Defs.Paths SFLean.Full.Cycles

theorem start_law_finite (N : ℕ) (L : Length) : IsFiniteMeasure (startLaw N L) := by
  let K : Set (Fin N → Fin 3 → ℝ) :=
    Set.pi univ (fun _ => Set.pi univ (fun _ => Icc 0 L.val))
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))
  let f : (Fin N → Fin 3 → ℝ) → Start N := fun X i => WithLp.toLp 2 (X i)
  have hf : Continuous f := by fun_prop
  have hsub : fundamentalCube N L ⊆ f '' K := by
    intro X hX
    refine ⟨fun i c => X i c, ?_, ?_⟩
    · intro i _ c _
      exact ⟨(hX i c).1, (hX i c).2.le⟩
    · rfl
  have : IsLocallyFiniteMeasure (configurationLebesgue N) := by
    unfold configurationLebesgue euclideanLebesgue
    infer_instance
  apply isFiniteMeasure_restrict.mpr
  exact ne_top_of_le_ne_top (hK.image hf).measure_ne_top (measure_mono hsub)

theorem normalized_euclidean_probability (N : ℕ) (β : Duration) (X Y : Start N) :
    IsProbabilityMeasure (normalizedEuclideanBridge N β X Y) := by
  have : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  have : IsProbabilityMeasure (independentNoise N) := by
    unfold independentNoise
    infer_instance
  constructor
  unfold normalizedEuclideanBridge
  rw [Measure.map_apply (measurable_euclideanPaths N β X Y) MeasurableSet.univ]
  simp

theorem endpoint_weight_le (N : ℕ) (β : Duration) (X Y : Start N) :
    endpointWeight N β X Y ≤
      ENNReal.ofReal (Real.rpow (4 * Real.pi * β.val) (-3 / 2 : ℝ)) ^ N := by
  unfold endpointWeight
  have hβ : 0 ≤ 4 * Real.pi * β.val :=
    mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) β.property.le
  calc
    _ ≤ ∏ _i : Fin N, ENNReal.ofReal (Real.rpow (4 * Real.pi * β.val) (-3 / 2 : ℝ)) := by
      apply Finset.prod_le_prod
      intro i _
      apply ENNReal.ofReal_le_ofReal
      unfold heatDensity
      apply mul_le_of_le_one_right (Real.rpow_nonneg hβ _)
      apply Real.exp_le_one_iff.mpr
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (mul_nonneg (by norm_num) β.property.le)
    _ = _ := by simp

theorem sector_law_finite (hk : EuclideanKernelMeasurableStatement)
    (N : ℕ) (L : Length) (β : Duration) (π : Equiv.Perm (Fin N)) (k : Sector N) :
    IsFiniteMeasure (sectorLaw N L β π k) := by
  have := start_law_finite N L
  let g : Start N → Measure (Sample N L) := fun X =>
    (euclideanBridge N β X (liftedEndpoint N L (fun i => X (π i)) k)).map
      (fun x => (⟨π, π.bijective⟩, projectedPath N L x))
  have hp : Measurable (fun x : ContainerPath N =>
      ((⟨π, π.bijective⟩, projectedPath N L x) : Sample N L)) := by
    apply measurable_const.prodMk
    have hproj : Continuous (projectedPath N L) := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun p : ContainerPath N × Time => projectConfiguration N L (p.1 p.2))
      unfold projectConfiguration project
      fun_prop
    exact hproj.measurable
  have hg : Measurable g := by
    have hxy : Measurable (fun X : Start N =>
        (X, liftedEndpoint N L (fun i => X (π i)) k)) :=
      measurable_id.prodMk (by unfold liftedEndpoint; fun_prop)
    have hbridge : Measurable (fun X : Start N =>
        euclideanBridge N β X (liftedEndpoint N L (fun i => X (π i)) k)) :=
      (hk N β).comp (f := fun X : Start N =>
        (X, liftedEndpoint N L (fun i => X (π i)) k)) hxy
    exact (Measure.measurable_map (fun x : ContainerPath N =>
      ((⟨π, π.bijective⟩, projectedPath N L x) : Sample N L)) hp).comp hbridge
  constructor
  change (startLaw N L).bind g univ < ⊤
  rw [Measure.bind_apply MeasurableSet.univ hg.aemeasurable]
  refine lt_of_le_of_lt (lintegral_mono
    (g := fun _ => ENNReal.ofReal (Real.rpow (4 * Real.pi * β.val) (-3 / 2 : ℝ)) ^ N)
    (fun X => ?_)) ?_
  · dsimp only [g]
    rw [Measure.map_apply hp MeasurableSet.univ]
    simp only [Set.preimage_univ, euclideanBridge, Measure.smul_apply, smul_eq_mul]
    have := normalized_euclidean_probability N β X
      (liftedEndpoint N L (fun i => X (π i)) k)
    rw [measure_univ, mul_one]
    exact endpoint_weight_le N β X _
  · rw [lintegral_const]
    exact ENNReal.mul_lt_top (by finiteness) (measure_lt_top _ _)

theorem permutation_path_sfinite (hk : EuclideanKernelMeasurableStatement)
    (N : ℕ) (L : Length) (β : Duration) (π : Equiv.Perm (Fin N)) :
    SFinite (permutationPathLaw N L β π) := by
  have (k : Sector N) : IsFiniteMeasure (sectorLaw N L β π k) :=
    sector_law_finite hk N L β π k
  unfold permutationPathLaw permutationLaw
  infer_instance

end SFLean.Full.W.CYW005
