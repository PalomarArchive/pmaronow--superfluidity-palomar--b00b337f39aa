module

public import SFLean.W.F2ENT001.CutoffFrames

@[expose] public section

namespace SFLean.Full.W.F2ENT001
noncomputable section
open SFLean.Full.Entropy
open Entropy.Fix Vendor.QuantumSSA
open scoped BigOperators ComplexOrder MatrixOrder

variable {A B C : Type*} [Encodable A] [Encodable B] [Encodable C]

omit [Encodable A] [Encodable B] [Encodable C] in
theorem middle_marginal (s : Triple A B C) (hc : Compatible s) (hd : TripleDensity s) :
    Marginal (middleSplit A B C) s.full s.middle := by
  intro i j
  have hsum : Summable (fun k : A × C =>
      inner ℂ (coordinateBasis _ ((k.1,i),k.2))
        (s.full (coordinateBasis _ ((k.1,j),k.2)))) := by
    apply summable_coefficients s.full hd.1.1 hd.1.2.summable
    · intro x y h
      exact Prod.ext (congrArg (fun z : (A × B) × C => z.1.1) h)
        (congrArg (fun z : (A × B) × C => z.2) h)
    · intro x y h
      exact Prod.ext (congrArg (fun z : (A × B) × C => z.1.1) h)
        (congrArg (fun z : (A × B) × C => z.2) h)
  calc
    inner ℂ (coordinateBasis B i) (s.middle (coordinateBasis B j)) =
        ∑' a, inner ℂ (coordinateBasis _ (a,i)) (s.left (coordinateBasis _ (a,j))) :=
      hc.2.2 i j
    _ = ∑' a, ∑' c, inner ℂ (coordinateBasis _ ((a,i),c))
        (s.full (coordinateBasis _ ((a,j),c))) := by
      apply tsum_congr
      intro a
      exact hc.1 (a,i) (a,j)
    _ = ∑' k : A × C, inner ℂ (coordinateBasis _ ((k.1,i),k.2))
        (s.full (coordinateBasis _ ((k.1,j),k.2))) := hsum.tsum_prod.symm

/-- Checked tensor cutoffs satisfy all four contraction comparisons. -/
theorem LocalEmbeddedOrderStatementV2_holds :
    SFLean.Full.Fix2.ENT.LocalEmbeddedOrderStatementV2 A B C := by
  intro s hc hd n
  change TripleDominated s (Entropy.Fix.localEmbeddedV2 s n)
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ContractionDominated s.full (embedMatrix (finiteVector3V2 n) (localMatrixV2 s n))
    refine ⟨frameProjection (finiteVector3V2 n),
      frameProjection_norm_le _ (finiteVector3_frame n), ?_⟩
    exact le_of_eq (embed_gram (finiteVector3V2 n) s.full)
  · change ContractionDominated s.middle (embedMatrix (finiteVector1V2 n)
      (ptrR (ptrL (assocMatrix (localMatrixV2 s n)))))
    rw [singleSlots_frame, middle_slice_matrix]
    exact decoded_slice_dominated (middleSplit A B C) s.full s.middle hd.1.1
      hd.1.2.summable (middle_marginal s hc hd) (singleSlots n)
      (paddedCoordinate_frame _ (singleSlots_injective n)) (pairSlots n) (pairSlots_injective n)
  · change ContractionDominated s.left (embedMatrix (finiteVector2V2 n)
      (ptrR (localMatrixV2 s n)))
    rw [pairSlots_frame, left_slice_matrix]
    exact decoded_slice_dominated (Equiv.refl _) s.full s.left hd.1.1
      hd.1.2.summable hc.1 (pairSlots n)
      (paddedCoordinate_frame _ (pairSlots_injective n)) (singleSlots n) (singleSlots_injective n)
  · change ContractionDominated s.right (embedMatrix (finiteVector2V2 n)
      (ptrL (assocMatrix (localMatrixV2 s n))))
    rw [pairSlots_frame, right_slice_matrix]
    exact decoded_slice_dominated (splitBC A B C) s.full s.right hd.1.1
      hd.1.2.summable hc.2.1 (pairSlots n)
      (paddedCoordinate_frame _ (pairSlots_injective n)) (singleSlots n) (singleSlots_injective n)

end
end SFLean.Full.W.F2ENT001
