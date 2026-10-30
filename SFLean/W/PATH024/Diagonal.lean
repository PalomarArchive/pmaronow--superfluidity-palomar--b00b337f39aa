module

public import SFLean.W.PATH024.Normalizer
public import SFLean.Full.Defs.Paths.OAIBridge

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.PATH024
open SFLean.Full.Defs.Paths

attribute [local irreducible] euclideanBridge torusBridge killedKernel sectorLaw

theorem measurable_permuted_survival (hj : EuclideanKernelMeasurableStatement)
    (hd : DomainMeasurableStatement) (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (π : Equiv.Perm (Fin N)) :
    Measurable (fun X : Start N => torusBridge N L β X (fun i => X (π i)) (survives N L a)) := by
  have hf : Measurable (fun X : Start N => (X, fun i => X (π i))) := by fun_prop
  exact (Measure.measurable_coe (hd.1 N L a).2.measurableSet).comp
    ((measurable_torusBridge hj N L β).comp hf)

theorem partition_start_integral (hj : EuclideanKernelMeasurableStatement)
    (hd : DomainMeasurableStatement) (N : ℕ) (L : Length) (a : ℝ) (β : Duration) :
    partition N L a β = ∫⁻ X, (N.factorial : ℝ≥0∞)⁻¹ *
      ∑ π : Equiv.Perm (Fin N), torusBridge N L β X (fun i => X (π i)) (survives N L a)
        ∂startLaw N L := by
  have hs := (hd.1 N L a).2.measurableSet
  have hsample : MeasurableSet {s : Sample N L | s.2 ∈ survives N L a} := hs.preimage measurable_snd
  unfold partition rawBose
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Measure.sum_apply _ hsample, tsum_fintype,
    lintegral_const_mul _ (Finset.measurable_sum _ fun π _ =>
      measurable_permuted_survival hj hd N L a β π),
    lintegral_finsetSum _ (fun π _ =>
      measurable_permuted_survival hj hd N L a β π)]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  rw [Measure.sum_apply _ hsample]
  have hm (k : Sector N) : Measurable (fun X : Start N =>
      euclideanBridge N β X (liftedEndpoint N L (fun i => X (π i)) k)
        (projectedPath N L ⁻¹' survives N L a)) := by
    have hf : Measurable (fun X : Start N =>
        (X, liftedEndpoint N L (fun i => X (π i)) k)) := by
      unfold liftedEndpoint
      fun_prop
    exact (Measure.measurable_coe ((continuous_projectedPath N L).measurable hs)).comp
      ((hj N β).comp hf)
  simp_rw [sectorLaw_apply N L β π _ _ hsample]
  change (∑' k : Sector N, ∫⁻ X,
    euclideanBridge N β X (liftedEndpoint N L (fun i => X (π i)) k)
      (projectedPath N L ⁻¹' survives N L a) ∂startLaw N L) = _
  rw [← lintegral_tsum (fun k => (hm k).aemeasurable)]
  apply lintegral_congr
  intro X
  unfold torusBridge
  rw [Measure.sum_apply _ hs]
  apply tsum_congr
  intro k
  exact (Measure.map_apply (continuous_projectedPath N L).measurable hs).symm

theorem torusBridge_zero_outside (he : EuclideanEndpointStatement)
    (hd : DomainMeasurableStatement) (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (X Y : Start N) (hX : projectConfiguration N L X ∉ allowed N L a) :
    torusBridge N L β X Y (survives N L a) = 0 := by
  unfold torusBridge
  rw [Measure.sum_apply _ (hd.1 N L a).2.measurableSet]
  apply ENNReal.tsum_eq_zero.mpr
  intro k
  rw [Measure.map_apply (continuous_projectedPath N L).measurable
    (hd.1 N L a).2.measurableSet]
  unfold euclideanBridge
  apply measure_eq_zero_iff_ae_notMem.mpr
  have ha := Measure.ae_smul_measure (he N β X (liftedEndpoint N L Y k)).2
    (endpointWeight N β X (liftedEndpoint N L Y k))
  filter_upwards [ha] with x hx
  intro hs
  exact hX (by simpa [projectedPath, hx.1] using hs zeroTime)

theorem killedKernel_project (hr : BridgeRepresentativeStatement)
    (N : ℕ) (L : Length) (a : ℝ) (β : Duration) (X Y : Start N) :
    killedKernel N L a β (projectConfiguration N L X) (projectConfiguration N L Y) =
      torusBridge N L β X Y (survives N L a) := by
  unfold killedKernel
  rw [hr N L β _ _ X Y (project_representative N L _) (project_representative N L _)]

theorem PartitionDiagonalStatement_holds : SFLean.Full.Winding.PartitionDiagonalStatement := by
  intro hj hr hd N L a β
  rw [partition_start_integral hj hd]
  have hf : Measurable (fun X : Configuration N L => symmetrizedKernel N L a β X X) :=
    (measurable_symmetrizedKernel hj hd N L a β).comp (measurable_id.prodMk measurable_id)
  rw [torusLebesgue, setLIntegral_map (hd.1 N L a).1.measurableSet hf
    (continuous_projectConfiguration N L).measurable]
  rw [← lintegral_indicator ((continuous_projectConfiguration N L).measurable
    (hd.1 N L a).1.measurableSet)]
  apply lintegral_congr
  intro X
  by_cases hX : projectConfiguration N L X ∈ allowed N L a
  · rw [Set.indicator_of_mem (show X ∈ projectConfiguration N L ⁻¹' allowed N L a from hX)]
    unfold symmetrizedKernel
    congr 1
    apply Finset.sum_congr rfl
    intro π _
    exact (killedKernel_project hr N L a β X (fun i => X (π i))).symm
  · rw [Set.indicator_of_notMem (show X ∉ projectConfiguration N L ⁻¹' allowed N L a from hX)]
    simp only [torusBridge_zero_outside OAIBridge.euclidean_endpoint hd N L a β X _ hX,
      Finset.sum_const_zero, mul_zero]

end SFLean.Full.W.PATH024
