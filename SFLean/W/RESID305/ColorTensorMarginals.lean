module

public import SFLean.Full.Contrib.CFD33.TensorCoordinates
public import SFLean.W.RESID14.Product
public import SFLean.W.RESID15.ColorPartialTrace

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators Topology

namespace SFLean.Full.W.RESID305
open Thermal.Energy Thermal.Spatial
open Contrib.CFD33 Contrib.RESID14 Contrib.AFD29

/-- Product coordinates carry the actual normalized masked operator to its sandwich. -/
theorem jointOperator_eq_sandwich {g : Geometry} {J : ℕ} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) (c : ProductCoordinates g J) (σ : State g J)
    (w : Fin (J+1) → ℝ) (j : Fin (J+1)) :
    jointOperator ⟨c.product j, c.inside j, c.outside j⟩
        (nativeConditional hm σ w j) =
      (w j)⁻¹ • RESID14.sandwich (RESID14.productSectorMap hm c j) σ := by
  simp only [jointOperator, nativeConditional, CFD33.conditionalOperator,
    Entropy.isometricImage, RESID14.sandwich, RESID14.productSectorMap,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc]

theorem ColorTensorMarginalsStatement_holds :
    SFLean.Full.Contrib.CFD33.ColorTensorMarginalsStatement := by
  intro p _hp J O m σ l hm hσ _hk hl hv
  obtain ⟨c, hc⟩ := RESID14.ProductCoordinatesStatement_holds p.geometry J
  let I : Entropy.Hilbert (ℕ × ℕ) →ₗᵢ[ℂ] Entropy.Hilbert ℕ :=
    RESID14.basisEmbedding (Entropy.coordinateBasis (ℕ × ℕ))
      (Denumerable.eqv (ℕ × ℕ)).toEmbedding
  let d : ColorCoordinates p.geometry J :=
    ⟨I.comp (c.product 0), fun _ => 0,
      fun j => (l.weight j)⁻¹ • RESID14.sandwich (RESID14.productSectorMap hm c j) σ,
      fun _ => I, c.inside, c.outside⟩
  have hspec := THW016.stateValid_spectral hσ
  intro j hj
  have hrep : ColorJointKernelRepresents σ m d j (l.weight j) := by
    refine ⟨hj, ?_⟩
    intro a b
    obtain ⟨hint, heq⟩ := RESID14.productSector_kernel hm hc hspec j d rfl rfl a b
    refine ⟨hint, ?_⟩
    change inner ℂ _
      (((l.weight j)⁻¹ • RESID14.sandwich (RESID14.productSectorMap hm c j) σ) _) = _
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_apply, inner_smul_right, heq]
    congr 1
    norm_cast
  have hvalid := hv.2.2 j hj
  have htrace := RESID15.color_partial_trace d hm hσ hl j hj
    (THW016.stateValid_spectral hvalid.1)
    (THW016.stateValid_spectral hvalid.2.2.2.1) hrep
  refine ⟨⟨c.product j, c.inside j, c.outside j⟩, ?_⟩
  rw [jointOperator_eq_sandwich]
  exact htrace

end SFLean.Full.W.RESID305
