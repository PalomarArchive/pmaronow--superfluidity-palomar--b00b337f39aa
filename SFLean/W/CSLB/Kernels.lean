module

public import SFLean.Full.Contrib.CSLB.Leaves
public import SFLean.W.SLW039.KernelSymmetry
public import SFLean.W.SLW041.ContainerKernel
public import SFLean.W.SLW041.Trace
public import SFLean.W.SLW028.BridgeFacts
public import SFLean.W.SLW027.EndpointSupport
public import SFLean.W.SLW037.PhysicalBounds

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.CSLB
open SFLean.Full.Contrib.CSLB
open SFLean.Full.Defs.Paths SFLean.Full.Challenge.V2.Stiffness

attribute [local irreducible] euclideanBridge containerKernel containerSymmetricKernel

theorem BridgeMeasurableStatement_holds : BridgeMeasurableStatement := by
  intro N L a Ω hΩ u
  exact SLW028.measurable_measure_restrict (PATH024.measurable_euclideanBridge N u)
    (SLW028.measurableSet_containerSurvives N L a Ω hΩ)

theorem BridgeEndpointStatement_holds : BridgeEndpointStatement := by
  intro N L a Ω u X Y
  exact ae_restrict_of_ae (SLW027.euclideanBridge_endpoints N u X Y)

theorem KernelMeasurableStatement_holds : KernelMeasurableStatement := by
  intro N L a Ω hΩ u
  classical
  have hm : Measurable (fun p : Start N × Start N => containerKernel N L a Ω u p.1 p.2) := by
    simp_rw [containerKernel_eq]
    exact (Measure.measurable_coe (SLW028.measurableSet_containerSurvives N L a Ω hΩ)).comp
      (PATH024.measurable_euclideanBridge N u)
  refine ⟨hm, ?_⟩
  unfold containerSymmetricKernel
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro π _
  have hp : Measurable (fun p : Start N × Start N => (p.1, fun i => p.2 (π i))) := by
    fun_prop
  exact hm.comp hp

theorem kernelMass_eq (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (u : Duration)
    (X Y : Start N) :
    SFLean.Full.Slabs.kernelMass (SFLean.Full.Slabs.containerGas N L a Ω 0) u (X,Y) =
      containerSymmetricKernel N L a Ω u X Y := by
  rw [SLW041.kernelMass_eq]
  unfold containerSymmetricKernel
  simp_rw [containerKernel_eq]
  rfl

theorem KernelSymmetryStatement_holds : KernelSymmetryStatement := by
  intro N L a Ω hΩ u X Y
  have hr := SLW039.euclideanBridge_survives_reverse N L a Ω hΩ u
  have hp := SLW041.container_killed_permute N L a Ω hΩ u
  refine ⟨by simpa only [containerKernel_eq] using hr X Y, ?_⟩
  rw [← kernelMass_eq, ← kernelMass_eq]
  exact (SLW039.kernelMass_symmetries (SFLean.Full.Slabs.containerGas N L a Ω 0) u
    hr (fun X Y π => hp π X Y) X Y (Equiv.refl _)).1

theorem KernelFiniteStatement_holds : KernelFiniteStatement := by
  intro N L a Ω u X Y
  classical
  unfold containerSymmetricKernel
  simp_rw [containerKernel_eq]
  apply ENNReal.mul_ne_top
  · exact ENNReal.inv_ne_top.mpr (by exact_mod_cast Nat.factorial_ne_zero N)
  · apply ENNReal.sum_ne_top.mpr
    intro π _
    exact ne_top_of_le_ne_top (PATH005.endpoint_weight_ne_top N u 0 0)
      (PATH005.euclidean_bridge_le N u X _ _)

theorem KernelCovarianceStatement_holds : KernelCovarianceStatement := by
  intro N L a Ω hΩ u X Y π
  simpa only [containerKernel_eq] using SLW041.container_killed_permute N L a Ω hΩ u π X Y

theorem LabelledConvolutionStatement_holds : LabelledConvolutionStatement := by
  intro N L a Ω hΩ u v X Z
  simpa only [containerKernel_eq, SFLean.Full.Contrib.ASLB.sumTime, addDuration] using
    SLW041.container_killed_split N L a Ω hΩ u v X Z

theorem PartitionBoundsStatement_holds : PartitionBoundsStatement := by
  intro N L a Ω u hN ha hΩ hbΩ hneΩ hcfg
  obtain ⟨hz, hf⟩ := PATH005.ContainerNormalizerStatement_holds
    PATH013.DomainMeasurableStatement_holds SLW037.bridge_small_ball
    N L a Ω u hN ha hΩ hbΩ hneΩ hcfg
  simpa only [SFLean.Full.Challenge.V2.CorrespondenceSCStiffnessPaths.containerPartition_eq] using
    (show 0 < containerPartition N L a Ω u ∧ containerPartition N L a Ω u ≠ ⊤ from
      ⟨pos_iff_ne_zero.mpr hz, hf⟩)

theorem SlabDictionaryStatement_holds : SlabDictionaryStatement := by
  intro N L a Ω β t h
  simp only [containerSlab, rawSegment, SFLean.Full.Contrib.CSLB.segment, survivingBridge,
    SFLean.Full.Challenge.V2.CorrespondenceSCStiffnessPaths.euclideanBridge_eq,
    SFLean.Full.Challenge.V2.CorrespondenceSCStiffnessPaths.containerSurvives_eq]
  rfl

theorem symmetricKernel_zero_left (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) (u : Duration) (X Y : Start N) (hX : X ∉ containerAllowed N L a Ω) :
    containerSymmetricKernel N L a Ω u X Y = 0 := by
  classical
  unfold containerSymmetricKernel
  have hz (π : Equiv.Perm (Fin N)) : containerKernel N L a Ω u X (fun i => Y (π i)) = 0 := by
    rw [(KernelSymmetryStatement_holds N L a Ω hΩ u X _).1]
    simpa only [containerKernel_eq] using SLW041.container_killed_zero_outside N L a Ω u _ X hX
  simp_rw [hz]
  simp

end SFLean.Full.W.CSLB
