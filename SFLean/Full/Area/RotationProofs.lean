module

public import SFLean.Full.Area.AlgebraProofs
public import SFLean.Full.Area.RotationNodes

@[expose] public section

/-! Finite configuration equivariance and normalization of the rotation law. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Area
open SFLean.Full.Defs.Paths

theorem gaussian_vector_rotation (hproj : GaussianVectorProjectionStatement)
    (htransfer : GaussianVectorRotationTransferStatement) : GaussianVectorRotationStatement :=
  htransfer hproj

theorem configuration_area_rotation : ConfigurationAreaRotationStatement := by
  intro halg N Q a s
  have hparticle (i : Fin N) :
      containerParticlePath N (rotateContainerPath N Q s.2) i =
        rotatePath Q (containerParticlePath N s.2 i) := rfl
  change (∑ i, singleArea (Q a) (containerParticlePath N (rotateContainerPath N Q s.2) i)) = _
  simp_rw [hparticle, halg.2.2.2.1]
  change (∑ i, determinant Q • Q (singleArea a (containerParticlePath N s.2 i))) =
    determinant Q • Q (∑ i, singleArea a (containerParticlePath N s.2 i))
  rw [map_sum, Finset.smul_sum]

theorem normalized_container_rotation : NormalizedContainerRotationStatement := by
  intro hraw hgeometry hproduct hbridge hkernel hdom N L a Ω t Q hopen
  have h := hraw hgeometry hproduct hbridge hkernel hdom N L a Ω t Q hopen
  have hz : containerPartition N L a (rotatedContainer Q Ω) t = containerPartition N L a Ω t := by
    change rawContainerBose N L a (rotatedContainer Q Ω) t univ = rawContainerBose N L a Ω t univ
    rw [← h.map_eq, Measure.map_apply h.measurable MeasurableSet.univ]
    rfl
  refine ⟨hz, ?_⟩
  unfold containerBose
  rw [hz]
  exact h.smul_measure ((containerPartition N L a Ω t)⁻¹)

end SFLean.Full.Area
