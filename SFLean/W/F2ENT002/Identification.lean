module

public import SFLean.W.F2ENT002.Cutoffs

@[expose] public section

namespace SFLean.Full.W.F2ENT002
noncomputable section
open SFLean.Full.Entropy
open scoped BigOperators Topology ComplexOrder Classical
open Filter ContinuousLinearMap InnerProductSpace
open Vendor.QuantumSSA

variable {A B C : Type*} [Encodable A] [Encodable B] [Encodable C]

def splitMiddle (A B C : Type*) : ((A × B) × C) ≃ B × (A × C) where
  toFun x := (x.1.2,(x.1.1,x.2))
  invFun x := ((x.2.1,x.1),x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem assocMatrix_entry {D E F : Type*} [Fintype D] [Fintype E] [Fintype F]
    [DecidableEq D] [DecidableEq E] [DecidableEq F]
    (M : Matrix ((D × E) × F) ((D × E) × F) ℂ) (i j : D × (E × F)) :
    assocMatrix M i j = M ((i.1,i.2.1),i.2.2) ((j.1,j.2.1),j.2.2) := rfl

theorem embed_eq_truncate {d X : Type*} [Fintype d] (v : d → Hilbert X)
    (M : Matrix d d ℂ) (T P : Operator X)
    (hP : (∑ i, rankOne ℂ (v i) (v i)) = P)
    (hM : ∀ i j, M i j = inner ℂ (v i) (T (v j))) :
    embedMatrix v M = P*T*P := by
  rw [← hP, ← embed_gram_eq]
  exact congrArg (embedMatrix v) (funext fun i => funext fun j => hM i j)

theorem embedded_full_eq (s : Triple A B C) (n : ℕ) :
    (Fix.localEmbeddedV2 s n).full = coordinateProjection
      ((encodedSet A n ×ˢ encodedSet B n) ×ˢ encodedSet C n) * s.full *
        coordinateProjection ((encodedSet A n ×ˢ encodedSet B n) ×ˢ encodedSet C n) := by
  exact embed_eq_truncate _ _ _ _ (frameProjection3 n) (fun _ _ => rfl)

theorem vector_left_slice (n : ℕ) (i : Fin (n+1) × Fin (n+1))
    (k : Fin (n+1)) (c : C) (hc : Encodable.decode₂ C k.val = some c) :
    Fix.finiteVector3V2 n (i,k) = sliceInclusion (Equiv.refl ((A × B) × C)) c
      (Fix.finiteVector2V2 n i) := by
  rcases i with ⟨i,j⟩
  cases ha : Encodable.decode₂ A i.val <;> cases hb : Encodable.decode₂ B j.val <;>
    simp [Fix.finiteVector3V2, Fix.finiteVector2V2, ha, hb, hc]

theorem vector_right_slice (n : ℕ) (i : Fin (n+1) × Fin (n+1))
    (k : Fin (n+1)) (a : A) (ha : Encodable.decode₂ A k.val = some a) :
    Fix.finiteVector3V2 n ((k,i.1),i.2) = sliceInclusion (splitBC A B C) a
      (Fix.finiteVector2V2 n i) := by
  rcases i with ⟨i,j⟩
  cases hb : Encodable.decode₂ B i.val <;> cases hc : Encodable.decode₂ C j.val <;>
    simp [Fix.finiteVector3V2, Fix.finiteVector2V2, ha, hb, hc, splitBC]

theorem vector_middle_slice (n : ℕ) (i k l : Fin (n+1))
    (a : A) (c : C) (ha : Encodable.decode₂ A k.val = some a)
    (hc : Encodable.decode₂ C l.val = some c) :
    Fix.finiteVector3V2 n ((k,i),l) = sliceInclusion (splitMiddle A B C) (a,c)
      (Fix.finiteVector1V2 n i) := by
  cases hb : Encodable.decode₂ B i.val <;>
    simp [Fix.finiteVector3V2, Fix.finiteVector1V2, ha, hb, hc, splitMiddle]

theorem embedded_left_eq (s : Triple A B C) (n : ℕ) :
    (Fix.localEmbeddedV2 s n).left = coordinateProjection (encodedSet A n ×ˢ encodedSet B n) *
      (∑ c ∈ encodedSet C n, sliceOperator (Equiv.refl ((A × B) × C)) s.full c) *
        coordinateProjection (encodedSet A n ×ˢ encodedSet B n) := by
  apply embed_eq_truncate _ _ _ _ (frameProjection2 n)
  intro i j
  simp only [ptrR, sum_apply, inner_sum]
  rw [← sum_decode n (fun c => inner ℂ (Fix.finiteVector2V2 n i)
    (sliceOperator (Equiv.refl ((A × B) × C)) s.full c (Fix.finiteVector2V2 n j)))]
  apply Finset.sum_congr rfl
  intro k hk
  cases hc : Encodable.decode₂ C k.val with
  | none => simp [Fix.localMatrixV2, Fix.finiteVector3V2, hc]
  | some c =>
    simp only [hc, Option.elim_some, Fix.localMatrixV2]
    rw [vector_left_slice n i k c hc, vector_left_slice n j k c hc]
    simp [sliceOperator, adjoint_inner_right]

theorem embedded_right_eq (s : Triple A B C) (n : ℕ) :
    (Fix.localEmbeddedV2 s n).right = coordinateProjection (encodedSet B n ×ˢ encodedSet C n) *
      (∑ a ∈ encodedSet A n, sliceOperator (splitBC A B C) s.full a) *
        coordinateProjection (encodedSet B n ×ˢ encodedSet C n) := by
  apply embed_eq_truncate _ _ _ _ (frameProjection2 n)
  intro i j
  simp only [ptrL, assocMatrix_entry, sum_apply, inner_sum]
  rw [← sum_decode n (fun a => inner ℂ (Fix.finiteVector2V2 n i)
    (sliceOperator (splitBC A B C) s.full a (Fix.finiteVector2V2 n j)))]
  apply Finset.sum_congr rfl
  intro k hk
  cases ha : Encodable.decode₂ A k.val with
  | none => simp [Fix.localMatrixV2, Fix.finiteVector3V2, ha]
  | some a =>
    simp only [ha, Option.elim_some, Fix.localMatrixV2]
    rw [vector_right_slice n i k a ha, vector_right_slice n j k a ha]
    simp [sliceOperator, adjoint_inner_right]

theorem embedded_middle_eq (s : Triple A B C) (n : ℕ) :
    (Fix.localEmbeddedV2 s n).middle = coordinateProjection (encodedSet B n) *
      (∑ ac ∈ encodedSet A n ×ˢ encodedSet C n,
        sliceOperator (splitMiddle A B C) s.full ac) * coordinateProjection (encodedSet B n) := by
  apply embed_eq_truncate _ _ _ _ (frameProjection1 n)
  intro i j
  simp only [ptrR, ptrL, assocMatrix_entry, sum_apply, inner_sum, Finset.sum_product]
  rw [Finset.sum_comm]
  rw [← sum_decode n (fun a => ∑ c ∈ encodedSet C n,
    inner ℂ (Fix.finiteVector1V2 n i)
      (sliceOperator (splitMiddle A B C) s.full (a,c) (Fix.finiteVector1V2 n j)))]
  apply Finset.sum_congr rfl
  intro k hk
  cases ha : Encodable.decode₂ A k.val with
  | none => simp [Fix.localMatrixV2, Fix.finiteVector3V2, ha]
  | some a =>
    simp only [ha, Option.elim_some]
    rw [← sum_decode n (fun c => inner ℂ (Fix.finiteVector1V2 n i)
      (sliceOperator (splitMiddle A B C) s.full (a,c) (Fix.finiteVector1V2 n j)))]
    apply Finset.sum_congr rfl
    intro l hl
    cases hc : Encodable.decode₂ C l.val with
    | none => simp [Fix.localMatrixV2, Fix.finiteVector3V2, hc]
    | some c =>
      simp only [hc, Option.elim_some, Fix.localMatrixV2]
      rw [vector_middle_slice n i k l a c ha hc, vector_middle_slice n j k l a c ha hc]
      simp [sliceOperator, adjoint_inner_right]

end
end SFLean.Full.W.F2ENT002
