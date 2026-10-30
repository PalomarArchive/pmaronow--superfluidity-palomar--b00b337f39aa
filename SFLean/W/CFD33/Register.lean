module

public import SFLean.W.CFD33.EnsembleEntropy
public import SFLean.W.SDX035.Basis

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Topology ComplexOrder

namespace SFLean.Full.W.CFD33
open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {k : ℕ}
variable {I : Type*}

abbrev Register (k : ℕ) (E : Type*) := PiLp 2 (fun _ : Fin k => E)

def registerInclusion (i : Fin k) : E →ₗᵢ[ℂ] Register k E where
  toFun := fun x : E => (PiLp.single 2 i x : Register k E)
  map_add' x y := PiLp.single_add 2 i
  map_smul' c x := by
    apply PiLp.ext
    intro j
    change (Pi.single i (c • x) : Fin k → E) j = c • (Pi.single i x : Fin k → E) j
    simp only [Pi.single_smul, Pi.smul_apply]
  norm_map' x := PiLp.norm_single 2 (fun _ : Fin k => E) i x

theorem registerInclusion_adjoint (i : Fin k) (x : Register k E) :
    (registerInclusion i).toContinuousLinearMap.adjoint x = x i := by
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact SDX035.inner_single_left i u x

def registerProjection (i : Fin k) : Register k E →L[ℂ] Register k E :=
  (registerInclusion i).toContinuousLinearMap ∘L
    (registerInclusion i).toContinuousLinearMap.adjoint

theorem registerProjection_apply (i : Fin k) (x : Register k E) :
    registerProjection i x = PiLp.single 2 i (x i) := by
  simp only [registerProjection, ContinuousLinearMap.comp_apply, registerInclusion_adjoint]
  rfl

theorem registerProjection_orthogonal :
    Entropy.OrthogonalSectors (registerProjection (E := E) (k := k)) := by
  classical
  refine ⟨fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [registerProjection, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  · apply ContinuousLinearMap.ext
    intro x
    simp only [mul_apply_eq_comp, registerProjection_apply, PiLp.single_eq_same]
  · intro i j hij
    apply ContinuousLinearMap.ext
    intro x
    simp only [mul_apply_eq_comp, registerProjection_apply,
      PiLp.single_eq_of_ne 2 hij, zero_apply]
    exact (PiLp.single_eq_zero_iff 2 i).mpr rfl
  · apply ContinuousLinearMap.ext
    intro x
    apply PiLp.ext
    intro i
    simp only [sum_apply, registerProjection_apply]
    change (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin k => E)
      (∑ j, PiLp.single 2 j (x j))) i = x i
    rw [map_sum, Finset.sum_apply]
    change (∑ j, (Pi.single j (x j) : Fin k → E) i) = x i
    simp

def registerMap (V : Fin k → E →L[ℂ] E) : E →L[ℂ] Register k E :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin k => E)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi V

omit [CompleteSpace E] in
theorem registerMap_apply (V : Fin k → E →L[ℂ] E) (x : E) (i : Fin k) :
    registerMap V x i = V i x := rfl

omit [CompleteSpace E] in
theorem registerMap_norm_sq (V : Fin k → E →L[ℂ] E) (x : E) :
    ‖registerMap V x‖ ^ 2 = ∑ i, ‖V i x‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ _

theorem registerProjection_map (V : Fin k → E →L[ℂ] E) (i : Fin k) :
    registerProjection i ∘L registerMap V =
      (registerInclusion i).toContinuousLinearMap ∘L V i := by
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.comp_apply, registerProjection_apply]
  rfl

def registerOperator (V : Fin k → E →L[ℂ] E) (A : E →L[ℂ] E) :
    Register k E →L[ℂ] Register k E := registerMap V ∘L A ∘L (registerMap V).adjoint

def conditionalOperator (V : Fin k → E →L[ℂ] E) (A : E →L[ℂ] E)
    (w : Fin k → ℝ) (i : Fin k) : E →L[ℂ] E :=
  (w i)⁻¹ • (V i ∘L A ∘L (V i).adjoint)

theorem register_block (V : Fin k → E →L[ℂ] E) (A : E →L[ℂ] E) (i : Fin k) :
    registerProjection i * registerOperator V A * registerProjection i =
      Entropy.isometricImage (registerInclusion i) (V i ∘L A ∘L (V i).adjoint) := by
  have hp := (registerProjection_orthogonal (E := E) (k := k)).1 i |>.1
  have he : (registerMap V).adjoint ∘L registerProjection i =
      (V i).adjoint ∘L (registerInclusion i).toContinuousLinearMap.adjoint := by
    have h := congrArg ContinuousLinearMap.adjoint (registerProjection_map V i)
    simpa only [ContinuousLinearMap.adjoint_comp, hp] using h
  change registerProjection i ∘L (registerMap V ∘L A ∘L (registerMap V).adjoint) ∘L
    registerProjection i = _
  rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, he,
    ← ContinuousLinearMap.comp_assoc (registerProjection i), registerProjection_map]
  simp only [Entropy.isometricImage, ContinuousLinearMap.comp_assoc]

theorem register_conditional (a : HilbertBasis I ℂ (Register k E))
    (V : Fin k → E →L[ℂ] E) (A : E →L[ℂ] E) (w : Fin k → ℝ)
    (hw : ∀ i, Entropy.sectorWeight a registerProjection (registerOperator V A) i = w i)
    (i : Fin k) :
    Entropy.sectorState a registerProjection (registerOperator V A) i =
      Entropy.isometricImage (registerInclusion i) (conditionalOperator V A w i) := by
  rw [Entropy.sectorState, hw i, register_block]
  simp only [Entropy.isometricImage, conditionalOperator,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]

end SFLean.Full.W.CFD33
