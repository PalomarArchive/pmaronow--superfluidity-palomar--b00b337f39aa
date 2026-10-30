module

public import SFLean.W.THX002.StateEntropy
public import SFLean.W.ENW026.UnitMiddle

@[expose] public section

noncomputable section

open scoped BigOperators Topology ComplexOrder

namespace SFLean.Full.W.THX002

open SFLean.Full.Thermal.Energy

def coordinateStateOperator {g : Geometry} {j : ℕ} {I : Type*}
    (a : HilbertBasis I ℂ (Scalar g j)) (σ : State g j) :
    SFLean.Full.Entropy.Operator I := a.repr.conjStarAlgEquiv (stateOperator σ)

theorem basis_repr_coordinate {g : Geometry} {j : ℕ} {I : Type*}
    (a : HilbertBasis I ℂ (Scalar g j)) (i : I) :
    a.repr (a i) = SFLean.Full.Entropy.coordinateBasis I i := by
  classical
  exact a.repr_self i

theorem basis_repr_symm_coordinate {g : Geometry} {j : ℕ} {I : Type*}
    (a : HilbertBasis I ℂ (Scalar g j)) (i : I) :
    a.repr.symm (SFLean.Full.Entropy.coordinateBasis I i) = a i := by
  rw [← basis_repr_coordinate a i, a.repr.symm_apply_apply]

theorem basis_conjugate_coefficient {g : Geometry} {j : ℕ} {I : Type*}
    (a : HilbertBasis I ℂ (Scalar g j)) (T : Scalar g j →L[ℂ] Scalar g j)
    (i k : I) :
    inner ℂ (SFLean.Full.Entropy.coordinateBasis I i)
      ((a.repr.conjStarAlgEquiv T) (SFLean.Full.Entropy.coordinateBasis I k)) =
        inner ℂ (a i) (T (a k)) := by
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, basis_repr_symm_coordinate,
    ← basis_repr_coordinate a i]
  exact a.repr.inner_map_map _ _

theorem basis_conjugate_diagonal {g : Geometry} {j : ℕ} {I : Type*}
    (a : HilbertBasis I ℂ (Scalar g j)) (T : Scalar g j →L[ℂ] Scalar g j) :
    SFLean.Full.Entropy.diagonal (SFLean.Full.Entropy.coordinateBasis I)
      (a.repr.conjStarAlgEquiv T) = SFLean.Full.Entropy.diagonal a T := by
  funext i
  exact congrArg Complex.re (basis_conjugate_coefficient a T i i)

theorem coordinateStateOperator_pair {g : Geometry} {j : ℕ} {I : Type*}
    (a : HilbertBasis I ℂ (Scalar g j)) {σ : State g j}
    (hσ : spectralStateValid σ) (i k : I) :
    inner ℂ (SFLean.Full.Entropy.coordinateBasis I i)
      (coordinateStateOperator a σ (SFLean.Full.Entropy.coordinateBasis I k)) =
        statePair σ (a i) (a k) := by
  rw [coordinateStateOperator, basis_conjugate_coefficient, stateOperator_pair hσ]

theorem coordinateStateOperator_density {g : Geometry} {j : ℕ} {I : Type*}
    (a : HilbertBasis I ℂ (Scalar g j)) {σ : State g j}
    (hσ : spectralStateValid σ) :
    SFLean.Full.Entropy.Density (SFLean.Full.Entropy.coordinateBasis I)
      (coordinateStateOperator a σ) := by
  have hA := stateOperator_density hσ a
  refine ⟨?_, ?_⟩
  · have hp := hA.1.conj_adjoint (a.repr : Scalar g j →L[ℂ] SFLean.Full.Entropy.Hilbert I)
    simpa only [coordinateStateOperator, LinearIsometryEquiv.conjStarAlgEquiv_apply,
      ← LinearIsometryEquiv.toContinuousLinearEquiv_symm,
      LinearIsometryEquiv.adjoint_eq_symm] using hp
  · change HasSum (SFLean.Full.Entropy.diagonal _ (a.repr.conjStarAlgEquiv _)) 1
    rw [basis_conjugate_diagonal]
    exact hA.2

theorem coordinateStateOperator_entropy_hasSum {g : Geometry} {j : ℕ} {I : Type*}
    (a : HilbertBasis I ℂ (Scalar g j)) {σ : State g j}
    (hσ : spectralStateValid σ) (hf : finiteEntropy σ) :
    HasSum (SFLean.Full.Entropy.diagonal (SFLean.Full.Entropy.coordinateBasis I)
      (SFLean.Full.Entropy.entropyOp (coordinateStateOperator a σ))) (entropy σ) := by
  rw [coordinateStateOperator,
    ENW026.conjugate_entropyOp a.repr _ (stateOperator_density hσ a).1,
    basis_conjugate_diagonal]
  exact stateOperator_entropy_hasSum hσ hf a

theorem coordinateStateOperator_finiteEntropy {g : Geometry} {j : ℕ} {I : Type*}
    (a : HilbertBasis I ℂ (Scalar g j)) {σ : State g j}
    (hσ : spectralStateValid σ) (hf : finiteEntropy σ) :
    SFLean.Full.Entropy.FiniteEntropy (SFLean.Full.Entropy.coordinateBasis I)
      (coordinateStateOperator a σ) :=
  (coordinateStateOperator_entropy_hasSum a hσ hf).summable

theorem coordinateStateOperator_entropy {g : Geometry} {j : ℕ} {I : Type*}
    (a : HilbertBasis I ℂ (Scalar g j)) {σ : State g j}
    (hσ : spectralStateValid σ) (hf : finiteEntropy σ) :
    SFLean.Full.Entropy.entropy (SFLean.Full.Entropy.coordinateBasis I)
      (coordinateStateOperator a σ) = entropy σ :=
  (coordinateStateOperator_entropy_hasSum a hσ hf).tsum_eq

end SFLean.Full.W.THX002
