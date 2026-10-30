module

public import SFLean.Full.Contrib.CCAL54.Dictionary

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.CCAL54
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.CCAL

def flatten (j : ℕ) : Config j ≃L[ℝ] (Direction j → ℝ) where
  toFun X p := X p.1 p.2
  invFun X i c := X (i, c)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def ambientEquiv (j : ℕ) : Config j ≃L[ℝ] SFLean.Full.Operators.Ambient j :=
  (flatten j).trans (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Direction j => ℝ)).symm

theorem flatten_preserving (j : ℕ) :
    MeasurePreserving (flatten j) (configLaw (.container univ) j)
      (Measure.pi fun _ : Direction j => realLaw) := by
  change MeasurePreserving (flatten j)
    (Measure.pi fun _ : Fin j => Measure.pi fun _ : Fin 3 => realLaw) _
  let : Measure.IsAddHaarMeasure realLaw := by unfold realLaw; infer_instance
  refine ⟨(flatten j).continuous.measurable, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (flatten j).continuous.measurable (MeasurableSet.univ_pi hs)]
  have he : (flatten j) ⁻¹' univ.pi s =
      univ.pi (fun i : Fin j => univ.pi (fun c : Fin 3 => s (i,c))) := by
    ext X
    simp only [mem_preimage, mem_univ_pi]
    exact ⟨fun h i c => h (i,c), fun h p => h p.1 p.2⟩
  rw [he, Measure.pi_pi]
  simp only [Measure.pi_pi]
  exact (Fintype.prod_prod_type (fun p : Direction j => realLaw (s p))).symm

theorem ambient_preserving (j : ℕ) :
    MeasurePreserving (ambientEquiv j) (configLaw (.container univ) j)
      (SFLean.Full.Operators.ambientLaw j) := by
  have h : MeasurePreserving (WithLp.toLp 2 : (Direction j → ℝ) →
      SFLean.Full.Operators.Ambient j) (Measure.pi fun _ => realLaw)
      (SFLean.Full.Operators.ambientLaw j) := by
    simpa only [realLaw, SFLean.Full.Operators.ambientLaw,
      OrthonormalBasis.addHaar_eq_volume, volume_pi] using
      PiLp.volume_preserving_toLp (Direction j)
  exact h.comp (flatten_preserving j)

theorem ambient_symm_preserving (j : ℕ) :
    MeasurePreserving (ambientEquiv j).symm (SFLean.Full.Operators.ambientLaw j)
      (configLaw (.container univ) j) :=
  (ambient_preserving j).symm (ambientEquiv j).toHomeomorph.toMeasurableEquiv

theorem ambient_position (j : ℕ) (X : Config j) (i : Fin j) :
    SFLean.Full.Operators.position (ambientEquiv j X) i = pointEquiv (X i) := rfl

theorem ambient_allowed (j : ℕ) (U : Set SFLean.Full.Operators.R3) (r : ℝ)
    (X : Config j) :
    ambientEquiv j X ∈ SFLean.Full.Operators.containerAllowed j U r ↔
      X ∈ allowed (.container (pointEquiv ⁻¹' U)) r j univ := by
  simp only [SFLean.Full.Operators.containerAllowed, allowed, mem_ofPred_eq,
    ambient_position, physicalRegion, mem_inter_iff, mem_preimage, mem_univ, and_true,
    distance, EuclideanSpace.dist_eq, pointEquiv, PiLp.coe_symm_continuousLinearEquiv,
    PiLp.toLp_apply, Real.dist_eq, sq_abs]

theorem ambient_permute (j : ℕ) (π : Equiv.Perm (Fin j)) (X : Config j) :
    ambientEquiv j (fun i => X (π i)) =
      SFLean.Full.Operators.ambientPermute π (ambientEquiv j X) := rfl

theorem ambient_single (j : ℕ) (p : Direction j) :
    ambientEquiv j (Pi.single p.1 (Pi.single p.2 1)) =
      EuclideanSpace.basisFun (Direction j) ℝ p := by
  classical
  ext q
  simp only [ambientEquiv, ContinuousLinearEquiv.trans_apply,
    PiLp.coe_symm_continuousLinearEquiv, PiLp.toLp_apply, flatten,
    ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    EuclideanSpace.basisFun_apply, PiLp.single_apply, Pi.single_apply]
  by_cases h₁ : q.1 = p.1 <;> by_cases h₂ : q.2 = p.2 <;>
    simp_all [Prod.ext_iff]

theorem ambient_symm_single (j : ℕ) (p : Direction j) :
    (ambientEquiv j).symm (EuclideanSpace.basisFun (Direction j) ℝ p) =
      Pi.single p.1 (Pi.single p.2 1) := by
  apply (ambientEquiv j).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, ambient_single]

theorem ambient_symm_permute (j : ℕ) (π : Equiv.Perm (Fin j))
    (Y : SFLean.Full.Operators.Ambient j) :
    (ambientEquiv j).symm (SFLean.Full.Operators.ambientPermute π Y) =
      (fun i => (ambientEquiv j).symm Y (π i)) := by
  apply (ambientEquiv j).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, ambient_permute,
    ContinuousLinearEquiv.apply_symm_apply]

theorem derivative_push (j : ℕ) {f : Config j → ℂ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f) (p : Direction j)
    (Y : SFLean.Full.Operators.Ambient j) :
    SFLean.Full.Operators.ambientDerivative j (f ∘ (ambientEquiv j).symm) p Y =
      derivative j f p ((ambientEquiv j).symm Y) := by
  change fderiv ℝ (f ∘ (ambientEquiv j).symm) Y _ = _
  rw [fderiv_comp Y (hf.differentiable (by simp) _)
    (ambientEquiv j).symm.differentiableAt]
  rw [(ambientEquiv j).symm.hasFDerivAt.fderiv]
  change fderiv ℝ f ((ambientEquiv j).symm Y)
    ((ambientEquiv j).symm (EuclideanSpace.basisFun (Direction j) ℝ p)) = _
  rw [ambient_symm_single]
  rfl

theorem derivative_pull (j : ℕ) {f : SFLean.Full.Operators.Ambient j → ℂ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f) (p : Direction j)
    (X : Config j) :
    derivative j (f ∘ ambientEquiv j) p X =
      SFLean.Full.Operators.ambientDerivative j f p (ambientEquiv j X) := by
  change fderiv ℝ (f ∘ ambientEquiv j) X _ = _
  rw [fderiv_comp X (hf.differentiable (by simp) _) (ambientEquiv j).differentiableAt]
  rw [(ambientEquiv j).hasFDerivAt.fderiv]
  change fderiv ℝ f (ambientEquiv j X)
    (ambientEquiv j (Pi.single p.1 (Pi.single p.2 1))) = _
  rw [ambient_single]
  rfl

end SFLean.Full.W.CCAL54
