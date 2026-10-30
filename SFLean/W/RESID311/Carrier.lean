module

public import SFLean.W.RESID311.Coordinates
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.RESID311

section Abstract
variable {H K ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Fintype ι]

 theorem adjoint_left (U : H →ₗᵢ[ℂ] K) (f : H) :
    U.toContinuousLinearMap.adjoint (U f) = f :=
  congrArg (fun T : H →L[ℂ] H => T f) U.adjoint_comp_self

 theorem jet_adjoint_left (U : H →ₗᵢ[ℂ] K) (z : Operators.FormJet H ι) :
    Fix2.MAG.mapJet U.toContinuousLinearMap.adjoint
      (Fix2.MAG.mapJet U.toContinuousLinearMap z) = z := by
  apply PiLp.ext
  intro p
  cases p <;> exact adjoint_left U _

 theorem closed_jet_image (U : H →ₗᵢ[ℂ] K) (S : Set (Operators.FormJet H ι)) :
    Fix2.MAG.mapJet U.toContinuousLinearMap '' closure S =
      closure (Fix2.MAG.mapJet U.toContinuousLinearMap '' S) :=
  Fix2.MAG.image_closure_of_inverse_on _ _ _
    (Fix2.MAG.continuous_mapJet _) (Fix2.MAG.continuous_mapJet _)
    (fun z _ => jet_adjoint_left U z)

 theorem map_mem_physical (T : H →L[ℂ] K)
    (D : Set (Operators.FormJet H ι)) (E : Set (Operators.FormJet K ι))
    (hDE : ∀ u ∈ D, Fix2.MAG.mapJet T u ∈ E)
    {f : H} (hf : f ∈ Operators.physicalSpace D) :
    T f ∈ Operators.physicalSpace E := by
  let P := (Operators.physicalSpace E).comap T.toLinearMap
  have hspan : Submodule.span ℂ (Operators.scalar '' D) ≤ P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, rfl⟩
    exact Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨Fix2.MAG.mapJet T u, hDE u hu, rfl⟩)
  exact (Submodule.topologicalClosure_minimal _ hspan
    ((Submodule.isClosed_topologicalClosure _).preimage T.continuous)) hf

 theorem physical_le_range (U : H →ₗᵢ[ℂ] K)
    (D : Set (Operators.FormJet H ι)) (E : Set (Operators.FormJet K ι))
    (hDE : Fix2.MAG.mapJet U.toContinuousLinearMap '' D = E) :
    Operators.physicalSpace E ≤ U.toLinearMap.range := by
  apply Submodule.topologicalClosure_minimal
  · apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, rfl⟩
    rw [← hDE] at hu
    obtain ⟨z, _, rfl⟩ := hu
    exact ⟨Operators.scalar z, rfl⟩
  · exact U.isometry.isClosedEmbedding.isClosed_range

 def physicalEquiv (U : H →ₗᵢ[ℂ] K)
    (D : Set (Operators.FormJet H ι)) (E : Set (Operators.FormJet K ι))
    (hDE : Fix2.MAG.mapJet U.toContinuousLinearMap '' D = E) :
    Operators.physicalSpace D ≃ₗᵢ[ℂ] Operators.physicalSpace E :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := U.toLinearMap.domRestrict (Operators.physicalSpace D) |>.codRestrict _
        (fun f => map_mem_physical U.toContinuousLinearMap D E
          (fun u hu => hDE ▸ mem_image_of_mem _ hu) f.property)
      norm_map' := fun f => U.norm_map f }
    (by
      intro g
      obtain ⟨f, hf⟩ := physical_le_range U D E hDE g.property
      have hg : U.toContinuousLinearMap.adjoint g ∈ Operators.physicalSpace D :=
        map_mem_physical U.toContinuousLinearMap.adjoint E D (by
          intro u hu
          rw [← hDE] at hu
          obtain ⟨z, hz, rfl⟩ := hu
          rwa [jet_adjoint_left]) g.property
      have he : U.toContinuousLinearMap.adjoint g = f := by
        rw [← hf]
        exact adjoint_left U f
      refine ⟨⟨f, he ▸ hg⟩, Subtype.ext hf⟩)

 theorem physicalEquiv_coe (U : H →ₗᵢ[ℂ] K)
    (D : Set (Operators.FormJet H ι)) (E : Set (Operators.FormJet K ι))
    (hDE : Fix2.MAG.mapJet U.toContinuousLinearMap '' D = E)
    (f : Operators.physicalSpace D) :
    (physicalEquiv U D E hDE f : K) = U f := rfl

 theorem scalar_domain_transport (U : H →ₗᵢ[ℂ] K)
    (D : Set (Operators.FormJet H ι)) (E : Set (Operators.FormJet K ι))
    (hDE : Fix2.MAG.mapJet U.toContinuousLinearMap '' D = E) (f : H) :
    (∃ u ∈ E, Operators.scalar u = U f) ↔
      ∃ z ∈ D, Operators.scalar z = f := by
  constructor
  · rintro ⟨u, hu, hs⟩
    rw [← hDE] at hu
    obtain ⟨z, hz, rfl⟩ := hu
    exact ⟨z, hz, U.injective hs⟩
  · rintro ⟨z, hz, hs⟩
    exact ⟨Fix2.MAG.mapJet U.toContinuousLinearMap z,
      hDE ▸ mem_image_of_mem _ hz, congrArg U hs⟩

end Abstract
end SFLean.Full.W.RESID311
