module

public import SFLean.W.F2MAG001.Reverse

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.F2MAG001
open SFLean.Full.Defs SFLean.Full.Magnetic SFLean.Full.Fix2.MAG

theorem liftAmbient_basis (N : ℕ) (d : Operators.Direction N) :
    liftAmbient N (Pi.single d.1 (Pi.single d.2 1)) =
      EuclideanSpace.basisFun (Operators.Direction N) ℝ d := by
  classical
  apply PiLp.ext
  intro e
  change (Pi.single d.1 (Pi.single d.2 (1 : ℝ)) : Operators.Lift N) e.1 e.2 = _
  by_cases h₁ : e.1 = d.1 <;> by_cases h₂ : e.2 = d.2 <;>
    simp [EuclideanSpace.basisFun_apply, Pi.single_apply, Prod.ext_iff, h₁, h₂]

theorem forward_derivative {N : ℕ} {M : Length} {f : Operators.Ambient N → ℂ}
    (hf : Differentiable ℝ f) (d : Operators.Direction N) (X : Paths.Configuration N M)
    (hX : X ∈ cell N M) :
    Operators.torusDerivative N M (forwardScalar N M f) d X =
      Operators.ambientDerivative N f d (canonicalAmbient N M X) := by
  let Y : Operators.Lift N := (liftAmbient N).symm (canonicalAmbient N M X)
  have hY : liftAmbient N Y ∈ ambientCube N M := by
    simpa only [Y, ContinuousLinearEquiv.apply_symm_apply] using canonical_mem_cube hX
  have hn : ∀ᶠ Z in 𝓝 Y, liftAmbient N Z ∈ ambientCube N M :=
    (liftAmbient N).continuous.continuousAt.eventually ((ambientCube_open N M).mem_nhds hY)
  have heq : (fun Z : Operators.Lift N =>
      forwardScalar N M f (Operators.project N M Z)) =ᶠ[𝓝 Y]
      (fun Z => f (liftAmbient N Z)) := by
    filter_upwards [hn] with Z hZ
    exact congrArg f (canonical_ambientProjection hZ)
  change fderiv ℝ (fun Z : Operators.Lift N =>
    forwardScalar N M f (Operators.project N M Z)) Y
      (Pi.single d.1 (Pi.single d.2 1)) = _
  rw [heq.fderiv_eq, fderiv_fun_comp Y (hf _) (liftAmbient N).differentiableAt]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.fderiv]
  change fderiv ℝ f (liftAmbient N Y)
    (liftAmbient N (Pi.single d.1 (Pi.single d.2 1))) = _
  rw [liftAmbient_basis]
  simp only [Y, ContinuousLinearEquiv.apply_symm_apply, Operators.ambientDerivative]

theorem torusDerivative_support {N : ℕ} {M : Length}
    (f : Paths.Configuration N M → ℂ) (d : Operators.Direction N) :
    tsupport (Operators.torusDerivative N M f d) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro X hX
  by_contra hout
  have heq : f =ᶠ[𝓝 X] 0 := notMem_tsupport_iff_eventuallyEq.mp hout
  have hp : ContinuousAt (Operators.project N M) (Operators.representative N M X) :=
    (OAI.HardSphere.continuous_project N M).continuousAt
  have hproj : Operators.project N M (Operators.representative N M X) = X :=
    OAI.HardSphere.project_representative N M X
  have ht : Tendsto (Operators.project N M)
      (𝓝 (Operators.representative N M X)) (𝓝 X) := by
    simpa only [ContinuousAt, hproj] using hp
  have hn := heq.comp_tendsto ht
  change (fun Y : Operators.Lift N => f (Operators.project N M Y)) =ᶠ[
    𝓝 (Operators.representative N M X)] (fun _ => (0 : ℂ)) at hn
  apply hX
  unfold Operators.torusDerivative
  rw [hn.fderiv_eq]
  simp

theorem reverse_derivative {N : ℕ} {M : Length} {f : Paths.Configuration N M → ℂ}
    (hf : Differentiable ℝ (fun Z : Operators.Lift N => f (Operators.project N M Z)))
    (d : Operators.Direction N) (X : Operators.Ambient N) (hX : X ∈ ambientCube N M) :
    Operators.ambientDerivative N (reverseScalar N M f) d X =
      Operators.torusDerivative N M f d (ambientProjection N M X) := by
  have heq : reverseScalar N M f =ᶠ[𝓝 X] (f ∘ ambientProjection N M) := by
    filter_upwards [(ambientCube_open N M).mem_nhds hX] with Y hY
    exact Set.indicator_of_mem hY _
  unfold Operators.ambientDerivative
  rw [heq.fderiv_eq]
  change fderiv ℝ
    ((fun Z : Operators.Lift N => f (Operators.project N M Z)) ∘ (liftAmbient N).symm) X
      (EuclideanSpace.basisFun (Operators.Direction N) ℝ d) = _
  rw [fderiv_comp X (hf _) (liftAmbient N).symm.differentiableAt]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.fderiv]
  change fderiv ℝ (fun Z : Operators.Lift N => f (Operators.project N M Z))
    ((liftAmbient N).symm X)
      ((liftAmbient N).symm (EuclideanSpace.basisFun (Operators.Direction N) ℝ d)) = _
  rw [← liftAmbient_basis N d, ContinuousLinearEquiv.symm_apply_apply]
  exact (OAI.HardSphere.coordDerivative_project f d ((liftAmbient N).symm X)).symm

theorem forward_symmetric {N : ℕ} {M : Length} {f : Operators.Ambient N → ℂ}
    (hf : ∀ (σ : Equiv.Perm (Fin N)) X, f (Operators.ambientPermute σ X) = f X) :
    ∀ (σ : Equiv.Perm (Fin N)) X,
      forwardScalar N M f (fun i => X (σ i)) = forwardScalar N M f X := by
  intro σ X
  exact hf σ (canonicalAmbient N M X)

theorem reverse_symmetric {N : ℕ} {M : Length} {f : Paths.Configuration N M → ℂ}
    (hf : ∀ (σ : Equiv.Perm (Fin N)) X, f (fun i => X (σ i)) = f X) :
    ∀ (σ : Equiv.Perm (Fin N)) X,
      reverseScalar N M f (Operators.ambientPermute σ X) = reverseScalar N M f X := by
  intro σ X
  have hcube : Operators.ambientPermute σ X ∈ ambientCube N M ↔ X ∈ ambientCube N M := by
    change (∀ i c, X (σ i, c) ∈ Ioo 0 M.val) ↔ ∀ i c, X (i, c) ∈ Ioo 0 M.val
    exact ⟨fun h i => by simpa only [σ.apply_symm_apply] using h (σ.symm i),
      fun h i => h (σ i)⟩
  by_cases hX : X ∈ ambientCube N M
  · simp only [reverseScalar, Set.indicator_of_mem hX,
      Set.indicator_of_mem (hcube.mpr hX), Function.comp_apply]
    exact hf σ (ambientProjection N M X)
  · simp only [reverseScalar, Set.indicator_of_notMem hX,
      Set.indicator_of_notMem (fun h => hX (hcube.mp h))]

end SFLean.Full.W.F2MAG001
