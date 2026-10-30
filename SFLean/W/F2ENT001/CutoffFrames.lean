module

public import SFLean.W.F2ENT001.Compression

@[expose] public section

namespace SFLean.Full.W.F2ENT001
noncomputable section
open SFLean.Full.Entropy
open Entropy.Fix Vendor.QuantumSSA
open scoped BigOperators

variable {A B C : Type*} [Encodable A] [Encodable B] [Encodable C]

def singleSlots {X : Type*} [Encodable X] (n : ℕ) (i : Fin (n+1)) : Option X :=
  Encodable.decode₂ X i.val

def pairSlots {X Y : Type*} [Encodable X] [Encodable Y] (n : ℕ)
    (i : Fin (n+1) × Fin (n+1)) : Option (X × Y) :=
  pairDecode (i.1.val,i.2.val)

theorem singleSlots_injective {X : Type*} [Encodable X] (n : ℕ) :
    ∀ i j x, singleSlots (X := X) n i = some x →
      singleSlots (X := X) n j = some x → i = j := by
  intro i j x hi hj
  exact Fin.ext ((Encodable.decode₂_eq_some.mp hi).symm.trans
    (Encodable.decode₂_eq_some.mp hj))

theorem pairSlots_injective {X Y : Type*} [Encodable X] [Encodable Y] (n : ℕ) :
    ∀ i j x, pairSlots (X := X) (Y := Y) n i = some x →
      pairSlots (X := X) (Y := Y) n j = some x → i = j := by
  intro i j x hi hj
  have h := ((pairDecode_eq_some _ x).mp hi).symm.trans ((pairDecode_eq_some _ x).mp hj)
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

theorem singleSlots_frame {X : Type*} [Encodable X] (n : ℕ) :
    finiteVector1V2 (A := X) n = paddedCoordinate (singleSlots n) := by
  funext i
  cases h : Encodable.decode₂ X i.val <;>
    simp [finiteVector1V2, paddedCoordinate, singleSlots, h]

theorem pairSlots_frame {X Y : Type*} [Encodable X] [Encodable Y] (n : ℕ) :
    finiteVector2V2 (A := X) (B := Y) n = paddedCoordinate (pairSlots n) := by
  funext i
  cases h : Encodable.decode₂ X i.1.val <;> cases k : Encodable.decode₂ Y i.2.val <;>
    simp [finiteVector2V2, paddedCoordinate, pairSlots, pairDecode, h, k]

def middleSplit (A B C : Type*) : ((A × B) × C) ≃ B × (A × C) where
  toFun x := (x.1.2,(x.1.1,x.2))
  invFun x := ((x.2.1,x.1),x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem left_slice_frame (n : ℕ) (i : Fin (n+1) × Fin (n+1)) (k : Fin (n+1)) :
    finiteVector3V2 (A := A) (B := B) (C := C) n (i,k) =
      (singleSlots n k).elim 0 (fun c => sliceFrame (Equiv.refl _) (pairSlots n) c i) := by
  cases ha : Encodable.decode₂ A i.1.val <;> cases hb : Encodable.decode₂ B i.2.val <;>
    cases hc : Encodable.decode₂ C k.val <;>
    simp [finiteVector3V2, singleSlots, pairSlots, pairDecode, sliceFrame, paddedCoordinate,
      ha, hb, hc]

theorem right_slice_frame (n : ℕ) (i : Fin (n+1) × Fin (n+1)) (k : Fin (n+1)) :
    finiteVector3V2 (A := A) (B := B) (C := C) n ((k,i.1),i.2) =
      (singleSlots n k).elim 0 (fun a => sliceFrame (splitBC A B C) (pairSlots n) a i) := by
  cases ha : Encodable.decode₂ A k.val <;> cases hb : Encodable.decode₂ B i.1.val <;>
    cases hc : Encodable.decode₂ C i.2.val <;>
    simp [finiteVector3V2, singleSlots, pairSlots, pairDecode, sliceFrame, paddedCoordinate,
      splitBC, ha, hb, hc]

theorem middle_slice_frame (n : ℕ) (i : Fin (n+1))
    (k : Fin (n+1) × Fin (n+1)) :
    finiteVector3V2 (A := A) (B := B) (C := C) n ((k.1,i),k.2) =
      (pairSlots n k).elim 0 (fun ac =>
        sliceFrame (middleSplit A B C) (singleSlots n) ac i) := by
  cases ha : Encodable.decode₂ A k.1.val <;> cases hb : Encodable.decode₂ B i.val <;>
    cases hc : Encodable.decode₂ C k.2.val <;>
    simp [finiteVector3V2, singleSlots, pairSlots, pairDecode, sliceFrame, paddedCoordinate,
      middleSplit, ha, hb, hc]

theorem left_slice_matrix (s : Triple A B C) (n : ℕ) :
    ptrR (localMatrixV2 s n) = ∑ k : Fin (n+1),
      (singleSlots (X := C) n k).elim 0 (sliceMatrix (Equiv.refl _) s.full (pairSlots n)) := by
  ext i j
  simp only [ptrR, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  simp only [localMatrixV2, left_slice_frame]
  cases h : singleSlots (X := C) n k <;> simp [sliceMatrix]

theorem right_slice_matrix (s : Triple A B C) (n : ℕ) :
    ptrL (assocMatrix (localMatrixV2 s n)) = ∑ k : Fin (n+1),
      (singleSlots (X := A) n k).elim 0 (sliceMatrix (splitBC A B C) s.full (pairSlots n)) := by
  ext i j
  change (∑ k, inner ℂ (finiteVector3V2 n ((k,i.1),i.2))
    (s.full (finiteVector3V2 n ((k,j.1),j.2)))) = _
  simp only [Matrix.sum_apply, right_slice_frame]
  apply Finset.sum_congr rfl
  intro k _
  cases h : singleSlots (X := A) n k <;> simp [sliceMatrix]

theorem middle_slice_matrix (s : Triple A B C) (n : ℕ) :
    ptrR (ptrL (assocMatrix (localMatrixV2 s n))) =
      ∑ k : Fin (n+1) × Fin (n+1), (pairSlots (X := A) (Y := C) n k).elim 0
        (sliceMatrix (middleSplit A B C) s.full (singleSlots n)) := by
  ext i j
  change (∑ c, ∑ a, inner ℂ (finiteVector3V2 n ((a,i),c))
    (s.full (finiteVector3V2 n ((a,j),c)))) = _
  rw [Finset.sum_comm]
  simp only [Matrix.sum_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  rw [middle_slice_frame n i (a,c), middle_slice_frame n j (a,c)]
  cases h : pairSlots (X := A) (Y := C) n (a,c) <;> simp [sliceMatrix]

end
end SFLean.Full.W.F2ENT001
