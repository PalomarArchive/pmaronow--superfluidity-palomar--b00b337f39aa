module

public import SFLean.Full.Entropy.Sectors
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique

@[expose] public section

namespace SFLean.Full.W.ENW026
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ContinuousFunctionalCalculus Classical
open SFLean.Full.Entropy

variable {A B C : Type*}

theorem conjugate_entropyOp
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (u : E ≃ₗᵢ[ℂ] F) (T : E →L[ℂ] E) (hT : T.IsPositive) :
    entropyOp (u.conjStarAlgEquiv T) = u.conjStarAlgEquiv (entropyOp T) := by
  have hp : (u.conjStarAlgEquiv T).IsPositive := by
    have h := hT.conj_adjoint (u : E →L[ℂ] F)
    simpa only [LinearIsometryEquiv.conjStarAlgEquiv_apply,
      ← LinearIsometryEquiv.toContinuousLinearEquiv_symm,
      LinearIsometryEquiv.adjoint_eq_symm] using h
  exact (StarAlgHomClass.map_cfc u.conjStarAlgEquiv Real.negMulLog T
    Real.continuous_negMulLog.continuousOn
    u.toContinuousLinearEquiv.conjContinuousAlgEquiv.continuous
    hT.isSelfAdjoint hp.isSelfAdjoint).symm

def reindexedBasis (e : A ≃ B) : HilbertBasis B ℂ (Hilbert A) :=
  HilbertBasis.mk ((coordinateBasis A).orthonormal.comp e.symm e.symm.injective) (by
    rw [e.symm.surjective.range_comp, (coordinateBasis A).dense_span])

def coordinateEquiv (e : A ≃ B) : Hilbert A ≃ₗᵢ[ℂ] Hilbert B :=
  (reindexedBasis e).repr

theorem coordinateEquiv_basis (e : A ≃ B) (i : A) :
    coordinateEquiv e (coordinateBasis A i) = coordinateBasis B (e i) := by
  classical
  have hb : reindexedBasis e (e i) = coordinateBasis A i := by
    simp [reindexedBasis]
  rw [← hb]
  exact (reindexedBasis e).repr_self (e i)

theorem coordinateEquiv_symm_basis (e : A ≃ B) (i : B) :
    (coordinateEquiv e).symm (coordinateBasis B i) = coordinateBasis A (e.symm i) := by
  apply (coordinateEquiv e).injective
  simp [coordinateEquiv_basis]

def transportOperator (e : A ≃ B) (T : Operator A) : Operator B :=
  (coordinateEquiv e).conjStarAlgEquiv T

theorem transport_coefficient (e : A ≃ B) (T : Operator A) (i j : B) :
    inner ℂ (coordinateBasis B i) (transportOperator e T (coordinateBasis B j)) =
      inner ℂ (coordinateBasis A (e.symm i)) (T (coordinateBasis A (e.symm j))) := by
  rw [transportOperator, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    coordinateEquiv_symm_basis]
  have hi := coordinateEquiv_basis e (e.symm i)
  simp only [Equiv.apply_symm_apply] at hi
  rw [← hi]
  exact (coordinateEquiv e).inner_map_map _ _

theorem transport_diagonal (e : A ≃ B) (T : Operator A) (i : B) :
    diagonal (coordinateBasis B) (transportOperator e T) i =
      diagonal (coordinateBasis A) T (e.symm i) := by
  exact congrArg Complex.re (transport_coefficient e T i i)

theorem transport_density (e : A ≃ B) (T : Operator A)
    (hT : Density (coordinateBasis A) T) :
    Density (coordinateBasis B) (transportOperator e T) := by
  refine ⟨?_, ?_⟩
  · have hp := hT.1.conj_adjoint (coordinateEquiv e : Hilbert A →L[ℂ] Hilbert B)
    simpa only [transportOperator, LinearIsometryEquiv.conjStarAlgEquiv_apply,
      ← LinearIsometryEquiv.toContinuousLinearEquiv_symm,
      LinearIsometryEquiv.adjoint_eq_symm] using hp
  · have heq : diagonal (coordinateBasis B) (transportOperator e T) =
        diagonal (coordinateBasis A) T ∘ e.symm := funext (transport_diagonal e T)
    rw [heq]
    exact (e.symm.hasSum_iff).2 hT.2

theorem transport_entropyOp (e : A ≃ B) (T : Operator A)
    (hT : Density (coordinateBasis A) T) :
    entropyOp (transportOperator e T) = transportOperator e (entropyOp T) := by
  exact conjugate_entropyOp (coordinateEquiv e) T hT.1

theorem transport_finite (e : A ≃ B) (T : Operator A)
    (hT : Density (coordinateBasis A) T) (hS : FiniteEntropy (coordinateBasis A) T) :
    FiniteEntropy (coordinateBasis B) (transportOperator e T) := by
  unfold FiniteEntropy
  rw [transport_entropyOp e T hT]
  change Summable (fun i => diagonal (coordinateBasis B) (transportOperator e (entropyOp T)) i)
  simp_rw [transport_diagonal]
  exact (e.symm.summable_iff).2 hS

theorem transport_entropy (e : A ≃ B) (T : Operator A)
    (hT : Density (coordinateBasis A) T) :
    entropy (coordinateBasis B) (transportOperator e T) = entropy (coordinateBasis A) T := by
  unfold entropy trace
  rw [transport_entropyOp e T hT]
  simp_rw [transport_diagonal]
  exact e.symm.tsum_eq _

theorem entropyOp_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :
    entropyOp (1 : E →L[ℂ] E) = 0 := by
  simp [entropyOp]

theorem coordinate_inner (i j : A) :
    inner ℂ (coordinateBasis A i) (coordinateBasis A j) = if i = j then 1 else 0 := by
  classical
  exact orthonormal_iff_ite.mp (coordinateBasis A).orthonormal i j

theorem unit_density : Density (coordinateBasis Unit) (1 : Operator Unit) := by
  refine ⟨ContinuousLinearMap.isPositive_one, ?_⟩
  have hd : diagonal (coordinateBasis Unit) (1 : Operator Unit) = fun _ => 1 := by
    funext i
    simp only [diagonal, one_apply_eq_self, coordinate_inner,
      ite_true, Complex.one_re]
  rw [hd]
  simp

theorem unit_finite : FiniteEntropy (coordinateBasis Unit) (1 : Operator Unit) := by
  exact (hasSum_fintype _).summable

theorem unit_entropy : entropy (coordinateBasis Unit) (1 : Operator Unit) = 0 := by
  simp [entropy, trace, entropyOp_one, diagonal]

theorem density_complex_trace (T : Operator A) (hT : Density (coordinateBasis A) T) :
    (∑' i, inner ℂ (coordinateBasis A i) (T (coordinateBasis A i))) = 1 := by
  have he (i : A) : inner ℂ (coordinateBasis A i) (T (coordinateBasis A i)) =
      (diagonal (coordinateBasis A) T i : ℂ) := by
    exact (hT.1.isSymmetric.coe_re_inner_self_apply _).symm
  simp_rw [he]
  exact (Complex.ofRealCLM.hasSum hT.2).tsum_eq

def insertMiddleEquiv (A B : Type*) : (A × B) ≃ ((A × Unit) × B) :=
  (Equiv.prodUnique A Unit).symm.prodCongr (Equiv.refl B)

def unitMiddleTriple (T : Operator (A × B)) (L : Operator A) (R : Operator B) :
    Triple A Unit B where
  full := transportOperator (insertMiddleEquiv A B) T
  middle := 1
  left := transportOperator (Equiv.prodUnique A Unit).symm L
  right := transportOperator (Equiv.uniqueProd B Unit).symm R

theorem unitMiddle_compatible (T : Operator (A × B)) (L : Operator A) (R : Operator B)
    (hL : Density (coordinateBasis A) L)
    (hl : Marginal (Equiv.refl _) T L) (hr : Marginal (Equiv.prodComm A B) T R) :
    Compatible (unitMiddleTriple T L R) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    change inner ℂ _ (transportOperator _ L _) = ∑' _, inner ℂ _ (transportOperator _ T _)
    simp_rw [transport_coefficient]
    exact hl i.1 j.1
  · intro i j
    change inner ℂ _ (transportOperator _ R _) = ∑' _, inner ℂ _ (transportOperator _ T _)
    simp_rw [transport_coefficient]
    exact hr i.2 j.2
  · intro i j
    change inner ℂ _ ((1 : Operator Unit) _) = ∑' _, inner ℂ _ (transportOperator _ L _)
    simp_rw [transport_coefficient]
    simp only [one_apply_eq_self, coordinate_inner]
    exact (density_complex_trace L hL).symm

theorem UnitMiddleTransportStatement_holds : UnitMiddleTransportStatement A B := by
  intro T L R hT hL hR hl hr hST hSL hSR
  refine ⟨unitMiddleTriple T L R, unitMiddle_compatible T L R hL hl hr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨transport_density _ T hT, unit_density, transport_density _ L hL,
      transport_density _ R hR⟩
  · exact ⟨transport_finite _ T hT hST, unit_finite, transport_finite _ L hL hSL,
      transport_finite _ R hR hSR⟩
  · exact transport_entropy _ T hT
  · exact unit_entropy
  · exact transport_entropy _ L hL
  · exact transport_entropy _ R hR

end
end SFLean.Full.W.ENW026
