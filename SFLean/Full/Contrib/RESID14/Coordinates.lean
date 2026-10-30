module

public import SFLean.Full.Contrib.AFD29.Coordinates
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped Topology BigOperators

namespace SFLean.Full.Contrib.RESID14
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.AFD29

/-- Separate species embeddings and their product embedding. -/
structure ProductCoordinates (g : Geometry) (J : ℕ) where
  inside : (j : Fin (J+1)) → Scalar g j.val →ₗᵢ[ℂ] Entropy.Hilbert ℕ
  outside : (j : Fin (J+1)) → Scalar g (J-j.val) →ₗᵢ[ℂ] Entropy.Hilbert ℕ
  product : Fin (J+1) → Scalar g J →ₗᵢ[ℂ] Entropy.Hilbert (ℕ × ℕ)

def ProductFrameRelation {g : Geometry} {J : ℕ} (c : ProductCoordinates g J) : Prop :=
  ∀ j a, ∀ᵐ X ∂colorConfigLaw g J j,
    (c.product j).toContinuousLinearMap.adjoint (Entropy.coordinateBasis _ a)
      (joinConfig (Nat.le_of_lt_succ j.isLt) X.1 X.2) =
    coordinateFrame (c.inside j) a.1 X.1 * coordinateFrame (c.outside j) a.2 X.2

/-- The product L² coordinate dictionary, independent of states and localization. -/
def ProductCoordinatesStatement : Prop :=
  ∀ g J, ∃ c : ProductCoordinates g J, ProductFrameRelation c

/-- Extend a finite Hilbert-space isometry on a closed subspace to a register. -/
def FiniteRegisterStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] (S : Submodule ℂ E),
    IsClosed (S : Set E) → ∀ k : ℕ, 0 < k →
    ∀ B : Fin k → E →L[ℂ] Entropy.Hilbert (ℕ × ℕ),
    (∀ u : S, (∑ j, ‖B j u‖ ^ 2) = ‖u‖ ^ 2) →
    ∃ (U : E →ₗᵢ[ℂ] Entropy.Hilbert ℕ)
      (P : Fin k → Entropy.Operator ℕ)
      (I : Fin k → Entropy.Hilbert (ℕ × ℕ) →ₗᵢ[ℂ] Entropy.Hilbert ℕ),
      Entropy.OrthogonalSectors P ∧ ∀ j (u : S), P j (U u) = I j (B j u)

end SFLean.Full.Contrib.RESID14
