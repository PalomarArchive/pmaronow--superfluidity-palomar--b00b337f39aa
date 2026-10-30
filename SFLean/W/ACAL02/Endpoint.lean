module

public import SFLean.W.FOX002.TorusDiagonal

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.ACAL02
open SFLean.Full.Defs.Paths

attribute [local irreducible] euclideanBridge torusBridge killedKernel sectorLaw

theorem torusBridge_start (N : ℕ) (L : Length) (β : Duration) (X Y : Start N) :
    ∀ᵐ x ∂torusBridge N L β X Y, x zeroTime = projectConfiguration N L X := by
  unfold torusBridge
  apply Measure.ae_sum_iff.mpr
  intro k
  apply (ae_map_iff (SFLean.Full.W.PATH024.continuous_projectedPath N L).measurable.aemeasurable
    (measurableSet_eq_fun (ContinuousMap.measurable_eval zeroTime) measurable_const)).mpr
  have he : ∀ᵐ x ∂euclideanBridge N β X (liftedEndpoint N L Y k),
      x zeroTime = X ∧ x oneTime = liftedEndpoint N L Y k := by
    unfold euclideanBridge
    exact Measure.ae_smul_measure
      (SFLean.Full.Defs.Paths.OAIBridge.euclidean_endpoint N β X (liftedEndpoint N L Y k)).2
      (endpointWeight N β X (liftedEndpoint N L Y k))
  filter_upwards [he] with x hx
  exact congrArg (projectConfiguration N L) hx.1

theorem torusBridge_start_event (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (X Y : Start N) (s : Set (Configuration N L)) :
    torusBridge N L β X Y {x | x ∈ survives N L a ∧ x zeroTime ∈ s} =
      s.indicator (fun _ => torusBridge N L β X Y (survives N L a))
        (projectConfiguration N L X) := by
  by_cases hX : projectConfiguration N L X ∈ s
  · rw [indicator_of_mem hX]
    apply measure_congr
    filter_upwards [torusBridge_start N L β X Y] with x hx
    simp only [hx, hX, and_true]
  · rw [indicator_of_notMem hX]
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [torusBridge_start N L β X Y] with x hx
    simp only [hx, hX, and_false, not_false_eq_true]

theorem rawBose_start_apply (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (s : Set (Configuration N L)) (hs : MeasurableSet s) :
    rawBose N L a β {z | z.2 zeroTime ∈ s} =
      ∫⁻ X in s, symmetrizedKernel N L a β X X ∂torusLebesgue N L := by
  let E : Set (Sample N L) := {z | z.2 ∈ survives N L a ∧ z.2 zeroTime ∈ s}
  have hsur := (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.1 N L a).2.measurableSet
  have hE : MeasurableSet E :=
    (hsur.preimage measurable_snd).inter
      (hs.preimage ((ContinuousMap.measurable_eval zeroTime).comp measurable_snd))
  have hbridge := SFLean.Full.W.PATH024.measurable_euclideanBridge
  have hm (π : Equiv.Perm (Fin N)) (k : Sector N) :
      Measurable (fun X : Start N =>
        euclideanBridge N β X (liftedEndpoint N L (fun i => X (π i)) k)
          ((fun x => (⟨π, π.bijective⟩, projectedPath N L x)) ⁻¹' E)) := by
    have hf : Measurable (fun X : Start N =>
        (X, liftedEndpoint N L (fun i => X (π i)) k)) := by
      unfold liftedEndpoint
      fun_prop
    have hg : Measurable (fun x : ContainerPath N =>
        (⟨π, π.bijective⟩, projectedPath N L x) : ContainerPath N → Sample N L) :=
      measurable_const.prodMk (SFLean.Full.W.PATH024.continuous_projectedPath N L).measurable
    exact (Measure.measurable_coe (hg hE)).comp ((hbridge N β).comp hf)
  have hmass (π : Equiv.Perm (Fin N)) :
      (∑' k : Sector N, sectorLaw N L β π k E) =
        ∫⁻ X, s.indicator (fun _ =>
          torusBridge N L β X (fun i => X (π i)) (survives N L a))
          (projectConfiguration N L X) ∂startLaw N L := by
    simp_rw [SFLean.Full.W.PATH024.sectorLaw_apply N L β π _ E hE]
    rw [← lintegral_tsum (fun k => (hm π k).aemeasurable)]
    apply lintegral_congr
    intro X
    rw [← torusBridge_start_event N L a β X (fun i => X (π i)) s]
    unfold torusBridge
    erw [Measure.sum_apply _
      (hsur.inter (hs.preimage (ContinuousMap.measurable_eval zeroTime)))]
    apply tsum_congr
    intro k
    exact (Measure.map_apply (SFLean.Full.W.PATH024.continuous_projectedPath N L).measurable
      (hsur.inter (hs.preimage (ContinuousMap.measurable_eval zeroTime)))).symm
  have hdiag : Measurable (fun X : Configuration N L => symmetrizedKernel N L a β X X) :=
    (SFLean.Full.W.FOX002.symmetrizedKernel_measurable N L a β).comp
      (measurable_id.prodMk measurable_id)
  erw [rawBose, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply ((hs.preimage
      ((ContinuousMap.measurable_eval zeroTime).comp measurable_snd)))]
  have hsets : {z : Sample N L | z.2 zeroTime ∈ s} ∩ {z | z.2 ∈ survives N L a} = E := by
    ext z
    exact and_comm
  erw [hsets, Measure.sum_apply _ hE, tsum_fintype]
  simp_rw [Measure.sum_apply _ hE, hmass]
  rw [torusLebesgue, setLIntegral_map hs hdiag
    (SFLean.Full.W.PATH024.continuous_projectConfiguration N L).measurable,
    ← lintegral_indicator
      ((SFLean.Full.W.PATH024.continuous_projectConfiguration N L).measurable hs)]
  erw [← lintegral_finsetSum _ (fun π _ =>
      ((SFLean.Full.W.PATH024.measurable_permuted_survival hbridge
        SFLean.Full.W.PATH013.DomainMeasurableStatement_holds N L a β π).indicator
          ((SFLean.Full.W.PATH024.continuous_projectConfiguration N L).measurable hs))),
    ← lintegral_const_mul _ (Finset.measurable_sum _ (fun π _ =>
      ((SFLean.Full.W.PATH024.measurable_permuted_survival hbridge
        SFLean.Full.W.PATH013.DomainMeasurableStatement_holds N L a β π).indicator
          ((SFLean.Full.W.PATH024.continuous_projectConfiguration N L).measurable hs))))]
  apply lintegral_congr
  intro X
  by_cases hX : projectConfiguration N L X ∈ s
  · simp only [mem_preimage, hX, indicator_of_mem, symmetrizedKernel]
    congr 1
    apply Finset.sum_congr rfl
    intro π _
    exact (SFLean.Full.W.PATH024.killedKernel_project
      SFLean.Full.W.PATH010.BridgeRepresentativeStatement_holds N L a β X
        (fun i => X (π i))).symm
  · simp [hX]

theorem rawBose_map_start (N : ℕ) (L : Length) (a : ℝ) (β : Duration) :
    (rawBose N L a β).map (fun z => z.2 zeroTime) =
      (torusLebesgue N L).withDensity (fun X => symmetrizedKernel N L a β X X) := by
  ext s hs
  erw [Measure.map_apply
    ((ContinuousMap.measurable_eval zeroTime).comp measurable_snd) hs,
    withDensity_apply _ hs]
  exact rawBose_start_apply N L a β s hs

theorem bose_map_start (N : ℕ) (L : Length) (a : ℝ) (β : Duration) :
    (bose N L a β).map (fun z => z.2 zeroTime) =
      (partition N L a β)⁻¹ •
        (torusLebesgue N L).withDensity (fun X => symmetrizedKernel N L a β X X) := by
  rw [bose, Measure.map_smul _
    (show AEMeasurable (fun z : Sample N L => z.2 zeroTime) (rawBose N L a β) from
      ((ContinuousMap.measurable_eval zeroTime).comp measurable_snd).aemeasurable),
    rawBose_map_start]

end SFLean.Full.W.ACAL02
