module

public import SFLean.Full.Slabs.LawNodes
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-! The vector winding and fixed dyadic-area representatives of the frozen paths.
Area equalities are measure-relative; no identity on all continuous paths is asserted.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Slabs
open SFLean.Full.Defs.Paths

/-- Only the measurable maps, separated from the normalization and analytic nodes. -/
def CoordinateMeasurableStatement : Prop := Physical fun N X _ _ G =>
  ∀ (β δ : Duration), δ.val < β.val →
    (∀ j : Fin (fullCount β δ), Measurable (fullPiece (N := N) (X := X) β δ j)) ∧
    Measurable (remainderPiece (N := N) (X := X) β δ) ∧
    (∀ j : Fin (fullCount β δ), Measurable (fullCuts (N := N) (X := X) β δ j)) ∧
    ∀ v : R3, Measurable (scalarPiece G v) ∧ Measurable (scalarRemainder (β := β) (δ := δ) G v)

def PieceMeasurableStatement : Prop := Physical fun _ _ _ _ G => Measurable G.piece
def PieceAdditivityStatement : Prop := Physical fun _ _ _ _ G =>
  ∀ (β δ : Duration), δ.val ≤ β.val → ∀ᵐ w ∂decomposedLaw G β δ,
    G.piece (Cat G β δ w) = ∑ j, G.piece (w.2 j)
def PieceMomentsStatement : Prop := Physical fun _ _ _ _ G =>
  ∀ (β δ : Duration), δ.val ≤ β.val → ∀ j : Fin (slabCount β δ),
    MemLp (fun w => G.piece (w.2 j)) 2 (decomposedLaw G β δ)

/-- The finite sum separates the full slabs from the optional remainder. -/
def SumSplitStatement : Prop :=
  ∀ (N : ℕ) (X : Type) [TopologicalSpace X] [MeasurableSpace X]
    (G : Gas N X) (β δ : Duration) (v : R3) (w : Decomposed N X β δ),
    (∑ j : Fin (slabCount β δ), scalarPiece G v (w.2 j)) =
      (∑ j : Fin (fullCount β δ), scalarPiece G v (fullPiece β δ j w)) +
        scalarRemainder G v (w.1, remainderPiece β δ w)

def ScalarAdditivityStatement : Prop := Physical fun _ _ _ _ G =>
  ∀ (β δ : Duration), δ.val < β.val → ∀ v : R3,
    ∀ᵐ w ∂decomposedLaw G β δ, scalarPiece G v (Cat G β δ w) =
      (∑ j, scalarPiece G v (fullPiece β δ j w)) +
        scalarRemainder G v (w.1, remainderPiece β δ w)
def ScalarMomentsStatement : Prop := Physical fun _ _ _ _ G =>
  ∀ (β δ : Duration), δ.val < β.val → ∀ v : R3,
    (∀ j : Fin (fullCount β δ),
      MemLp (fun w => scalarPiece G v (fullPiece β δ j w)) 2 (decomposedLaw G β δ)) ∧
    MemLp (fun w => scalarRemainder G v (w.1, remainderPiece β δ w)) 2 (decomposedLaw G β δ)

theorem scalar_additivity_of_vector
    {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (G : Gas N X) (β δ : Duration) (v : R3) (hsplit : SumSplitStatement)
    (hadd : ∀ᵐ w ∂decomposedLaw G β δ,
      G.piece (Cat G β δ w) = ∑ j, G.piece (w.2 j)) :
    ∀ᵐ w ∂decomposedLaw G β δ, scalarPiece G v (Cat G β δ w) =
      (∑ j, scalarPiece G v (fullPiece β δ j w)) +
        scalarRemainder G v (w.1, remainderPiece β δ w) := by
  filter_upwards [hadd] with w hw
  calc
    scalarPiece G v (Cat G β δ w) = ∑ j, scalarPiece G v (w.2 j) := by
      simp only [scalarPiece, hw, inner_sum]
    _ = _ := hsplit N X G β δ v w

end SFLean.Full.Slabs
