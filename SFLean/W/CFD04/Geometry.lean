module

public import SFLean.W.CFD04.Transport

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CFD04
open SFLean.Full.Contrib.CFD SFLean.Full.Thermal.Energy

theorem coordinates_basis (j : ℕ) (p : Direction j) :
    coordinates j (EuclideanSpace.basisFun (Direction j) ℝ p) =
      Pi.single p.1 (Pi.single p.2 1) := by
  ext i c
  change EuclideanSpace.basisFun (Direction j) ℝ p (i,c) = _
  by_cases hi : i = p.1 <;> by_cases hc : c = p.2 <;>
    simp [EuclideanSpace.basisFun_apply, PiLp.single_apply, Prod.ext_iff, hi, hc]

theorem derivative_comp_coordinates (j : ℕ) (f : Config j → ℂ)
    (hf : Differentiable ℝ f) (p : Direction j) :
    Operators.ambientDerivative j (f ∘ coordinates j) p =
      derivative j f p ∘ coordinates j := by
  funext X
  have hd := (hf (coordinates j X)).hasFDerivAt.comp X (coordinates j).hasFDerivAt
  change fderiv ℝ (f ∘ coordinates j) X _ = fderiv ℝ f (coordinates j X) _
  rw [hd.fderiv, ContinuousLinearMap.comp_apply]
  exact congrArg (fderiv ℝ f (coordinates j X)) (coordinates_basis j p)

theorem derivative_comp_coordinates_symm (j : ℕ) (f : Operators.Ambient j → ℂ)
    (hf : Differentiable ℝ f) (p : Direction j) :
    derivative j (f ∘ (coordinates j).symm) p =
      Operators.ambientDerivative j f p ∘ (coordinates j).symm := by
  funext X
  have hd := (hf ((coordinates j).symm X)).hasFDerivAt.comp X
    (coordinates j).symm.hasFDerivAt
  have hb : (coordinates j).symm (Pi.single p.1 (Pi.single p.2 1)) =
      EuclideanSpace.basisFun (Direction j) ℝ p := by
    rw [← coordinates_basis, ContinuousLinearEquiv.symm_apply_apply]
  change fderiv ℝ (f ∘ (coordinates j).symm) X _ =
    fderiv ℝ f ((coordinates j).symm X) _
  rw [hd.fderiv, ContinuousLinearMap.comp_apply]
  exact congrArg (fderiv ℝ f ((coordinates j).symm X)) hb

theorem coordinates_allowed (U : Set Defs.Paths.R3) (j : ℕ) (r : ℝ)
    (X : Operators.Ambient j) :
    coordinates j X ∈ allowed (.container (pointEquiv ⁻¹' U)) r j univ ↔
      X ∈ Operators.containerAllowed j U r := by
  have he (i k : Fin j) :
      distance (.container (pointEquiv ⁻¹' U)) (coordinates j X i) (coordinates j X k) =
        dist (Operators.position X i) (Operators.position X k) := by
    change Real.sqrt (∑ c, (X (i,c) - X (k,c))^2) = _
    simp [EuclideanSpace.dist_eq, Real.dist_eq, sq_abs, Operators.position]
  simp only [allowed, mem_ofPred_eq, physicalRegion, mem_inter_iff, mem_preimage,
    mem_univ, and_true, Operators.containerAllowed]
  change (∀ i, Operators.position X i ∈ U) ∧ _ ↔ _
  simp only [he]

theorem coordinates_permute (j : ℕ) (π : Equiv.Perm (Fin j))
    (X : Operators.Ambient j) :
    coordinates j (Operators.ambientPermute π X) = fun i => coordinates j X (π i) := rfl

theorem coordinates_symm_permute (j : ℕ) (π : Equiv.Perm (Fin j)) (X : Config j) :
    (coordinates j).symm (fun i => X (π i)) =
      Operators.ambientPermute π ((coordinates j).symm X) := rfl

end SFLean.Full.W.CFD04
