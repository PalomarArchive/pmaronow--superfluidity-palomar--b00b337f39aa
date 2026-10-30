module

public import SFLean.Full.Entropy.Fix.Frames
public import SFLean.Full.Entropy.Fix.Positivity

@[expose] public section

namespace SFLean.Full.Entropy.Fix
noncomputable section
open scoped BigOperators Topology ComplexOrder MatrixOrder
variable {A B C : Type*} [Encodable A] [Encodable B] [Encodable C]

theorem coordinate_ne_zero {X : Type*} (x : X) : coordinateBasis X x ≠ 0 := by
  intro h
  have hn := (coordinateBasis X).orthonormal.norm_eq_one x
  rw [h, norm_zero] at hn
  norm_num at hn

theorem full_zero_middle (n : ℕ) (i : Fin (n+1))
    (hi : finiteVector1V2 (A := B) n i = 0) (a c : Fin (n+1)) :
    (finiteVector3V2 n ((a,i),c) : Hilbert ((A × B) × C)) = 0 := by
  cases hb : Encodable.decode₂ B i.val with
  | none => simp [finiteVector3V2, hb]
  | some b =>
    have h : coordinateBasis B b = 0 := by simpa [finiteVector1V2, hb] using hi
    exact (coordinate_ne_zero b h).elim

theorem full_zero_left (n : ℕ) (i : Fin (n+1) × Fin (n+1))
    (hi : finiteVector2V2 (A := A) (B := B) n i = 0) (c : Fin (n+1)) :
    (finiteVector3V2 n (i,c) : Hilbert ((A × B) × C)) = 0 := by
  cases ha : Encodable.decode₂ A i.1.val with
  | none => simp [finiteVector3V2, ha]
  | some a =>
    cases hb : Encodable.decode₂ B i.2.val with
    | none => simp [finiteVector3V2, hb]
    | some b =>
      have h : coordinateBasis (A × B) (a,b) = 0 := by
        simpa [finiteVector2V2, ha, hb] using hi
      exact (coordinate_ne_zero (a,b) h).elim

theorem full_zero_right (n : ℕ) (i : Fin (n+1) × Fin (n+1))
    (hi : finiteVector2V2 (A := B) (B := C) n i = 0) (a : Fin (n+1)) :
    (finiteVector3V2 n ((a,i.1),i.2) : Hilbert ((A × B) × C)) = 0 := by
  cases hb : Encodable.decode₂ B i.1.val with
  | none => simp [finiteVector3V2, hb]
  | some b =>
    cases hc : Encodable.decode₂ C i.2.val with
    | none => simp [finiteVector3V2, hc]
    | some c =>
      have h : coordinateBasis (B × C) (b,c) = 0 := by
        simpa [finiteVector2V2, hb, hc] using hi
      exact (coordinate_ne_zero (b,c) h).elim

open Vendor.QuantumSSA in
theorem local_frame_matrices_v2 (A B C : Type*) [Encodable A] [Encodable B] [Encodable C] :
    LocalFrameMatricesStatementV2 A B C := by
  intro s hd n
  obtain ⟨hf0,hf1,hf2,hf3⟩ := finite_decoded_frames_v2 A B C n
  have hM := positive_gram_matrix s.full hd.1.1 (finiteVector3V2 n)
  have hL := ptrR_posSemidef hM
  have hR := ptrL_posSemidef
    (reindexHom_posSemidef _ hM : (assocMatrix (localMatrixV2 s n)).PosSemidef)
  have hB := ptrR_posSemidef hR
  refine ⟨⟨hf0.1,hf0.2,hM,?_⟩, ⟨hf1.1,hf1.2,hB,?_⟩,
    ⟨hf2.1,hf2.2,hL,?_⟩, ⟨hf3.1,hf3.2,hR,?_⟩⟩
  · intro i hi j
    constructor <;> simp [localMatrixV2, hi]
  · intro i hi j
    have hz := full_zero_middle (A := A) (B := B) (C := C) n i hi
    constructor <;> simp [ptrR, ptrL, assocMatrix, reindexHom, localMatrixV2, hz]
  · intro i hi j
    have hz := full_zero_left (A := A) (B := B) (C := C) n i hi
    constructor <;> simp [ptrR, localMatrixV2, hz]
  · intro i hi j
    have hz := full_zero_right (A := A) (B := B) (C := C) n i hi
    constructor <;> simp [ptrL, assocMatrix, reindexHom, localMatrixV2, hz]

end
end SFLean.Full.Entropy.Fix
