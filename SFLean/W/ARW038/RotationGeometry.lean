module

public import SFLean.Full.Area.RotationNodes
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace SFLean.Full.W.ARW038

open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem euclideanLebesgue_rotation (Q : Orthogonal) :
    MeasurePreserving Q euclideanLebesgue euclideanLebesgue := by
  simpa only [euclideanLebesgue, OrthonormalBasis.addHaar_eq_volume] using
    Q.measurePreserving

theorem configurationLebesgue_rotation (N : ℕ) (Q : Orthogonal) :
    MeasurePreserving (rotateConfiguration N Q) (configurationLebesgue N)
      (configurationLebesgue N) := by
  exact measurePreserving_pi (fun _ : Fin N => euclideanLebesgue)
    (fun _ : Fin N => euclideanLebesgue)
    (hν := fun _ => inferInstanceAs
      (SigmaFinite (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.addHaar))
    (fun _ => euclideanLebesgue_rotation Q)

theorem mem_dilated_rotatedContainer_iff (L : Length) (Q : Orthogonal)
    (Ω : Set R3) (x : R3) :
    Q x ∈ dilatedContainer (rotatedContainer Q Ω) L ↔ x ∈ dilatedContainer Ω L := by
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, h⟩
    refine ⟨z, hz, Q.injective ?_⟩
    simpa only [map_smul] using h
  · rintro ⟨z, hz, rfl⟩
    exact ⟨Q z, ⟨z, hz, rfl⟩, (map_smul Q L.val z).symm⟩

theorem mem_containerAllowed_rotation_iff (N : ℕ) (L : Length) (a : ℝ)
    (Ω : Set R3) (Q : Orthogonal) (X : Start N) :
    rotateConfiguration N Q X ∈ containerAllowed N L a (rotatedContainer Q Ω) ↔
      X ∈ containerAllowed N L a Ω := by
  simp only [containerAllowed, Set.mem_ofPred_eq, rotateConfiguration,
    mem_dilated_rotatedContainer_iff, ← map_sub, LinearIsometryEquiv.norm_map]

theorem image_containerAllowed_rotation (N : ℕ) (L : Length) (a : ℝ)
    (Ω : Set R3) (Q : Orthogonal) :
    rotateConfiguration N Q '' containerAllowed N L a Ω =
      containerAllowed N L a (rotatedContainer Q Ω) := by
  ext X
  constructor
  · rintro ⟨Y, hY, rfl⟩
    exact (mem_containerAllowed_rotation_iff N L a Ω Q Y).2 hY
  · intro hX
    have hinv : rotateConfiguration N Q (rotateConfiguration N Q.symm X) = X := by
      funext i
      exact Q.apply_symm_apply (X i)
    refine ⟨rotateConfiguration N Q.symm X, ?_, hinv⟩
    apply (mem_containerAllowed_rotation_iff N L a Ω Q _).1
    rwa [hinv]

theorem mem_containerSurvives_rotation_iff (N : ℕ) (L : Length) (a : ℝ)
    (Ω : Set R3) (Q : Orthogonal) (x : ContainerPath N) :
    rotateContainerPath N Q x ∈ containerSurvives N L a (rotatedContainer Q Ω) ↔
      x ∈ containerSurvives N L a Ω := by
  change (∀ t : Time, rotateConfiguration N Q (x t) ∈
    containerAllowed N L a (rotatedContainer Q Ω)) ↔
    ∀ t : Time, x t ∈ containerAllowed N L a Ω
  simp only [mem_containerAllowed_rotation_iff]

theorem ConfigurationRotationGeometryStatement_holds :
    SFLean.Full.Area.ConfigurationRotationGeometryStatement := by
  intro N L a Ω Q _
  exact ⟨configurationLebesgue_rotation N Q, image_containerAllowed_rotation N L a Ω Q,
    mem_containerSurvives_rotation_iff N L a Ω Q⟩

end SFLean.Full.W.ARW038
