module

public import SFLean.Full.NCRI.GeometryNodes
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace SFLean.Full.W.LNX025

open SFLean.Full.NCRI

theorem rotation_measurePreserving (Q : Rotation) : MeasurePreserving Q leb leb := by
  simpa only [leb, SFLean.Full.Defs.Paths.euclideanLebesgue,
    (EuclideanSpace.basisFun (Fin 3) ℝ).addHaar_eq_volume] using Q.measurePreserving

theorem rotation_geometric (Ω : Set R3) (Q : Rotation) (hΩ : geometric Ω) :
    geometric (rotate Q Ω) := by
  exact ⟨Q.toHomeomorph.isOpenMap Ω hΩ.1,
    Q.isometry.lipschitzWith.isBounded_image hΩ.2.1, hΩ.2.2.image Q⟩

theorem rotation_size (Ω : Set R3) (Q : Rotation) : size (rotate Q Ω) = size Ω := by
  unfold size rotate
  congr 1
  have hp := (rotation_measurePreserving Q.symm).measure_preimage_emb
    Q.symm.toHomeomorph.measurableEmbedding Ω
  have hi : Q.symm ⁻¹' Ω = Q '' Ω := by
    ext x
    exact ⟨fun hx => ⟨Q.symm x, hx, Q.apply_symm_apply x⟩,
      fun ⟨y, hy, hxy⟩ => by
        simpa only [Set.mem_preimage, ← hxy, Q.symm_apply_apply] using hy⟩
  rwa [hi] at hp

theorem rotation_gradientSquare (g : R3 → ℝ) (Q : Rotation) (x : R3) :
    gradientSquare (g ∘ Q.symm) x = gradientSquare g (Q.symm x) := by
  unfold gradientSquare
  have hf := Q.symm.toContinuousLinearEquiv.comp_right_fderiv (f := g) (x := x)
  simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv] at hf
  rw [hf]
  exact congrArg (fun r : ℝ => r ^ 2)
    (ContinuousLinearMap.opNorm_comp_linearIsometryEquiv (fderiv ℝ g (Q.symm x)) Q.symm)

theorem rotation_cutoffMass (g : R3 → ℝ) (Q : Rotation) :
    cutoffMass (g ∘ Q.symm) = cutoffMass g := by
  exact (rotation_measurePreserving Q.symm).integral_comp
    Q.symm.toHomeomorph.measurableEmbedding (fun x => g x ^ 2)

theorem rotation_cutoffEnergy (g : R3 → ℝ) (Q : Rotation) :
    cutoffEnergy (g ∘ Q.symm) = cutoffEnergy g := by
  unfold cutoffEnergy
  rw [rotation_cutoffMass]
  congr 1
  simp_rw [rotation_gradientSquare]
  exact (rotation_measurePreserving Q.symm).integral_comp
    Q.symm.toHomeomorph.measurableEmbedding (gradientSquare g)

theorem rotation_bulkCutoff (Ω : Set R3) (g : R3 → ℝ) (Q : Rotation)
    (hg : bulkCutoff Ω g) : bulkCutoff (rotate Q Ω) (g ∘ Q.symm) := by
  rcases hg with ⟨hsmooth, hcompact, hsupp, hb, hm, he, hpos, hhalf⟩
  refine ⟨hsmooth.comp Q.symm.contDiff,
    hcompact.comp_homeomorph Q.symm.toHomeomorph, ?_,
    fun x => hb (Q.symm x), ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx' : Q.symm x ∈ tsupport g := by
      exact (tsupport_comp_eq_preimage g Q.symm.toHomeomorph).le hx
    exact ⟨Q.symm x, hsupp hx', Q.apply_symm_apply x⟩
  · exact (rotation_measurePreserving Q.symm).integrable_comp_of_integrable hm
  · have hgrad : gradientSquare (g ∘ Q.symm) = gradientSquare g ∘ Q.symm :=
      funext (rotation_gradientSquare g Q)
    rw [hgrad]
    exact (rotation_measurePreserving Q.symm).integrable_comp_of_integrable he
  · rwa [rotation_cutoffMass]
  · rwa [rotation_cutoffMass, rotation_size]

theorem rotation_inverse (Ω : Set R3) (Q : Rotation) :
    rotate Q.symm (rotate Q Ω) = Ω := by
  simp [rotate, ← Set.image_comp]

theorem rotation_cutoffEnergies (Ω : Set R3) (Q : Rotation) :
    cutoffEnergies (rotate Q Ω) = cutoffEnergies Ω := by
  ext e
  constructor
  · rintro ⟨g, hg, he⟩
    refine ⟨g ∘ Q, ?_, ?_⟩
    · simpa only [LinearIsometryEquiv.symm_symm, rotation_inverse] using
        rotation_bulkCutoff (rotate Q Ω) g Q.symm hg
    · exact he.trans (by
        simpa only [LinearIsometryEquiv.symm_symm] using
          (rotation_cutoffEnergy g Q.symm).symm)
  · rintro ⟨g, hg, he⟩
    exact ⟨g ∘ Q.symm, rotation_bulkCutoff Ω g Q hg, by rwa [rotation_cutoffEnergy]⟩

theorem ShapeRotationStatement_holds : SFLean.Full.NCRI.ShapeRotationStatement := by
  intro Ω Q hΩ
  refine ⟨rotation_geometric Ω Q hΩ, rotation_size Ω Q, ?_⟩
  simp only [shapeScale, rotation_size, rotation_cutoffEnergies]

end SFLean.Full.W.LNX025
