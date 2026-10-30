module

public import SFLean.Full.Contrib.ASLB.Leaves
public import SFLean.W.FOX002.TorusDiagonal
public import SFLean.W.SLW027.EndpointSupport
public import SFLean.W.SLW028.BridgeFacts
public import SFLean.W.NIX001.PathProbability

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.ASLB
open SFLean.Full.Contrib.ASLB
open SFLean.Full.Defs.Paths

theorem BridgeMeasurableStatement_holds : BridgeMeasurableStatement := by
  intro N L a u
  apply SLW028.measurable_measure_restrict
  · exact SLW028.torusGas_bridge_family N L a u
  · exact SLW028.measurableSet_survives N L a

theorem BridgeEndpointStatement_holds : BridgeEndpointStatement := by
  intro N L a u X Y
  exact ae_restrict_of_ae (SLW027.torusBridge_endpoints N L u X Y)

theorem KernelMeasurableStatement_holds : KernelMeasurableStatement := by
  intro N L a u
  exact ⟨PATH024.measurable_killedKernel PATH024.measurable_euclideanBridge
    PATH013.DomainMeasurableStatement_holds N L a u,
    FOX002.symmetrizedKernel_measurable N L a u⟩

theorem KernelSymmetryStatement_holds : KernelSymmetryStatement := by
  intro N L a u X Y
  exact ⟨(PATH011.TorusKilledSymmetryStatement_holds N L a u X Y).1,
    FOX002.symmetrizedKernel_symmetry N L a u X Y⟩

theorem KernelFiniteStatement_holds : KernelFiniteStatement := by
  intro N L a u X Y
  exact FOX002.TorusKernelFiniteStatementV2_holds N L a u X Y

theorem KernelCovarianceStatement_holds : KernelCovarianceStatement := by
  intro N L a u X Y π
  exact (PATH011.TorusKilledSymmetryStatement_holds N L a u X Y).2 π

theorem LabelledConvolutionStatement_holds : LabelledConvolutionStatement := by
  intro N L a u v X Z
  have hsupport : Function.support (fun Y =>
      killedKernel N L a u X Y * killedKernel N L a v Y Z) ⊆ allowed N L a := by
    intro Y hY
    by_contra hnot
    exact hY (by dsimp only; rw [PATH012.killedKernel_zero_of_endpoint
      PATH013.DomainMeasurableStatement_holds N L a u X Y hnot, zero_mul])
  rw [← setLIntegral_eq_of_support_subset hsupport]
  by_cases hX : X ∈ allowed N L a
  · by_cases hZ : Z ∈ allowed N L a
    · exact PATH012.TorusKilledSplitStatement_holds PATH024.measurable_euclideanBridge
        PATH018.euclidean_split PATH010.BridgeRepresentativeStatement_holds
        PATH013.DomainMeasurableStatement_holds N L a u v X Z hX hZ
    · simp only [PATH012.killedKernel_zero_of_endpoint
        PATH013.DomainMeasurableStatement_holds N L a v _ Z hZ,
        PATH012.killedKernel_zero_of_endpoint
          PATH013.DomainMeasurableStatement_holds N L a (sumTime u v) X Z hZ,
        mul_zero, lintegral_zero]
  · simp only [FOX002.killedKernel_zero_left N L a u X _ hX,
      FOX002.killedKernel_zero_left N L a (sumTime u v) X Z hX,
      zero_mul, lintegral_zero]

attribute [local irreducible] killedKernel symmetrizedKernel

theorem MixedConvolutionStatement_holds : MixedConvolutionStatement := by
  intro N L a u v X Z
  let c : ℝ≥0∞ := (N.factorial : ℝ≥0∞)⁻¹
  have hm (π : Equiv.Perm (Fin N)) : Measurable (fun Y =>
      killedKernel N L a u X Y * killedKernel N L a v Y (fun i => Z (π i))) :=
    ((PATH024.measurable_killedKernel PATH024.measurable_euclideanBridge
      PATH013.DomainMeasurableStatement_holds N L a u).comp
        (measurable_const.prodMk measurable_id)).mul
      ((PATH024.measurable_killedKernel PATH024.measurable_euclideanBridge
        PATH013.DomainMeasurableStatement_holds N L a v).comp
          (measurable_id.prodMk measurable_const))
  have hexpand (Y : Configuration N L) :
      killedKernel N L a u X Y * symmetrizedKernel N L a v Y Z =
        c * ∑ π : Equiv.Perm (Fin N),
          killedKernel N L a u X Y * killedKernel N L a v Y (fun i => Z (π i)) := by
    unfold symmetrizedKernel
    rw [← mul_assoc, mul_comm _ c, mul_assoc, Finset.mul_sum]
  rw [show (fun Y => killedKernel N L a u X Y * symmetrizedKernel N L a v Y Z) =
    (fun Y => c * ∑ π : Equiv.Perm (Fin N),
      killedKernel N L a u X Y * killedKernel N L a v Y (fun i => Z (π i)))
      from funext hexpand]
  conv_rhs => unfold symmetrizedKernel
  rw [lintegral_const_mul]
  · rw [lintegral_finsetSum]
    · congr 1
      apply Finset.sum_congr rfl
      intro π _
      exact LabelledConvolutionStatement_holds N L a u v X (fun i => Z (π i))
    · intro π _
      exact hm π
  · apply Finset.measurable_sum
    intro π _
    exact hm π

attribute [local semireducible] killedKernel symmetrizedKernel

theorem PartitionBoundsStatement_holds : PartitionBoundsStatement := by
  intro N L a u ha hne
  obtain ⟨hz, hf⟩ := NIX001.partition_regular N L a u ha hne
  exact ⟨pos_iff_ne_zero.mpr hz, hf⟩

theorem SlabDictionaryStatement_holds : SlabDictionaryStatement := by
  intro N L a β t h
  rfl

end SFLean.Full.W.ASLB
