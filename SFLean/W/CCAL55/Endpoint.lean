module

public import SFLean.Full.Contrib.CCAL55.HeatDensity
public import SFLean.W.FOX006.ContainerMass

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.CCAL55
open SFLean.Full.Contrib.CCAL55
open SFLean.Full.Defs.Paths

attribute [local irreducible] euclideanBridge

theorem bridge_start (N : ℕ) (β : Duration) (X Y : Start N) :
    ∀ᵐ x ∂euclideanBridge N β X Y, x zeroTime = X := by
  unfold euclideanBridge
  filter_upwards [Measure.ae_smul_measure
    (OAIBridge.euclidean_endpoint N β X Y).2 (endpointWeight N β X Y)] with x hx
  exact hx.1

theorem bridge_start_event (N : ℕ) (L : Length) (a : ℝ) (U : Set R3)
    (β : Duration) (X Y : Start N) (s : Set (Start N)) :
    euclideanBridge N β X Y {x | x ∈ containerSurvives N L a U ∧ x zeroTime ∈ s} =
      s.indicator (fun _ => euclideanBridge N β X Y (containerSurvives N L a U)) X := by
  by_cases hX : X ∈ s
  · rw [indicator_of_mem hX]
    apply measure_congr
    filter_upwards [bridge_start N β X Y] with x hx
    simp only [hx, hX, and_true]
  · rw [indicator_of_notMem hX]
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [bridge_start N β X Y] with x hx
    simp only [hx, hX, and_false, not_false_eq_true]

theorem boseKernelMass_measurable (N : ℕ) (L : Length) (a : ℝ) (U : Set R3)
    (hU : IsOpen U) (β : Duration) :
    Measurable (fun z : Start N × Start N => boseKernelMass N L a U β z.1 z.2) := by
  have hs := (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2 N L a U hU).2.measurableSet
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro π _
  have hc : Measurable (fun z : Start N × Start N => (z.1, fun i => z.2 (π i))) := by
    fun_prop
  exact ((Measure.measurable_coe hs).comp
    (SFLean.Full.W.PATH005.measurable_euclidean_bridge N β)).comp hc

theorem rawContainerBose_start_apply (N : ℕ) (L : Length) (a : ℝ) (U : Set R3)
    (hU : IsOpen U) (β : Duration) (s : Set (Start N)) (hs : MeasurableSet s) :
    rawContainerBose N L a U β {z | z.2 zeroTime ∈ s} =
      ∫⁻ X in s, boseKernelMass N L a U β X X ∂configurationLebesgue N := by
  let S := containerSurvives N L a U
  let A := containerAllowed N L a U
  let E : Set (ContainerSample N) := {z | z.2 ∈ S ∧ z.2 zeroTime ∈ s}
  have hS : MeasurableSet S :=
    (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2 N L a U hU).2.measurableSet
  have hstart : Measurable (fun z : ContainerSample N => z.2 zeroTime) :=
    (ContinuousMap.measurable_eval zeroTime).comp measurable_snd
  have hE : MeasurableSet E := (hS.preimage measurable_snd).inter (hs.preimage hstart)
  have hm (π : Equiv.Perm (Fin N)) : Measurable (fun X : Start N =>
      euclideanBridge N β X (fun i => X (π i)) S) :=
    SFLean.Full.W.PATH005.measurable_survival_integrand N β π S hS
  have hsector (π : Equiv.Perm (Fin N)) :
      containerSectorLaw N L a U β π E =
        ∫⁻ X, s.indicator (fun X => euclideanBridge N β X (fun i => X (π i)) S) X
          ∂configurationLebesgue N := by
    rw [containerSectorLaw, Measure.bind_apply hE
      (SFLean.Full.W.PATH005.measurable_container_kernel N β π).aemeasurable]
    have hpoint (X : Start N) :
        ((euclideanBridge N β X (fun i => X (π i))).map
          (fun x => ((⟨π, π.bijective⟩ : PermCode N), x))) E =
        s.indicator (fun X => euclideanBridge N β X (fun i => X (π i)) S) X := by
      erw [Measure.map_apply (measurable_const.prodMk measurable_id) hE]
      exact bridge_start_event N L a U β X _ s
    simp_rw [hpoint]
    apply setLIntegral_eq_of_support_subset
    intro X hX
    by_contra hout
    apply hX
    by_cases hXs : X ∈ s
    · rw [indicator_of_mem hXs]
      exact SFLean.Full.W.FOX006.containerBridge_zero_outside N L a U β X _ hout
    · exact indicator_of_notMem hXs _
  erw [rawContainerBose, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (hs.preimage hstart)]
  have hsets : {z : ContainerSample N | z.2 zeroTime ∈ s} ∩ {z | z.2 ∈ S} = E := by
    ext z
    exact and_comm
  erw [hsets, Measure.sum_apply _ hE, tsum_fintype]
  simp_rw [hsector]
  rw [← lintegral_finsetSum _ (fun π _ => (hm π).indicator hs),
    ← lintegral_const_mul _ (Finset.measurable_sum _ (fun π _ => (hm π).indicator hs)),
    ← lintegral_indicator hs]
  apply lintegral_congr
  intro X
  by_cases hX : X ∈ s <;> simp [boseKernelMass, hX, S]

theorem rawContainerBose_map_start (N : ℕ) (L : Length) (a : ℝ) (U : Set R3)
    (hU : IsOpen U) (β : Duration) :
    (rawContainerBose N L a U β).map (fun z => z.2 zeroTime) =
      (configurationLebesgue N).withDensity (fun X => boseKernelMass N L a U β X X) := by
  ext s hs
  erw [Measure.map_apply ((ContinuousMap.measurable_eval zeroTime).comp measurable_snd) hs,
    withDensity_apply _ hs]
  exact rawContainerBose_start_apply N L a U hU β s hs

theorem containerBose_map_start (N : ℕ) (L : Length) (a : ℝ) (U : Set R3)
    (hU : IsOpen U) (β : Duration) :
    (containerBose N L a U β).map (fun z => z.2 zeroTime) =
      (containerPartition N L a U β)⁻¹ •
        (configurationLebesgue N).withDensity (fun X => boseKernelMass N L a U β X X) := by
  rw [containerBose, Measure.map_smul _
    (show AEMeasurable (fun z : ContainerSample N => z.2 zeroTime)
      (rawContainerBose N L a U β) from
      ((ContinuousMap.measurable_eval zeroTime).comp measurable_snd).aemeasurable),
    rawContainerBose_map_start N L a U hU β]

theorem containerPartition_eq_diagonal (N : ℕ) (L : Length) (a : ℝ) (U : Set R3)
    (hU : IsOpen U) (β : Duration) :
    containerPartition N L a U β =
      ∫⁻ X, boseKernelMass N L a U β X X ∂configurationLebesgue N := by
  have h := rawContainerBose_start_apply N L a U hU β univ MeasurableSet.univ
  simpa [containerPartition] using h

end SFLean.Full.W.CCAL55
