module

public import SFLean.Full.Entropy.Fix.Embedding
public import SFLean.Full.Entropy.Fix.Mass

@[expose] public section

namespace SFLean.Full.Entropy.Fix
noncomputable section
open scoped BigOperators ComplexOrder MatrixOrder

variable {X d : Type*}

def paddedCoordinate (f : d → Option X) (i : d) : Hilbert X :=
  match f i with
  | none => 0
  | some x => coordinateBasis X x

def PaddedFrame (v : d → Hilbert X) : Prop :=
  (∀ i, v i = 0 ∨ ‖v i‖ = 1) ∧
  (∀ i j, i ≠ j → inner ℂ (v i) (v j) = 0)

theorem paddedCoordinate_frame (f : d → Option X)
    (hf : ∀ i j x, f i = some x → f j = some x → i = j) :
    PaddedFrame (paddedCoordinate f) := by
  constructor
  · intro i
    cases hi : f i with
    | none => exact Or.inl (by simp [paddedCoordinate, hi])
    | some x => exact Or.inr (by simp [paddedCoordinate, hi,
        (coordinateBasis X).orthonormal.norm_eq_one])
  · intro i j hij
    cases hi : f i with
    | none => simp [paddedCoordinate, hi]
    | some x =>
      cases hj : f j with
      | none => simp [paddedCoordinate, hj]
      | some y =>
        simp only [paddedCoordinate, hi, hj]
        apply (coordinateBasis X).orthonormal.2
        intro hxy
        subst y
        exact hij (hf i j x hi hj)

variable {A B C : Type*} [Encodable A] [Encodable B] [Encodable C]

def pairDecode (i : ℕ × ℕ) : Option (A × B) :=
  match Encodable.decode₂ A i.1, Encodable.decode₂ B i.2 with
  | some a, some b => some (a,b)
  | _, _ => none

theorem pairDecode_eq_some (i : ℕ × ℕ) (x : A × B) :
    pairDecode i = some x ↔ (Encodable.encode x.1, Encodable.encode x.2) = i := by
  rcases i with ⟨i,j⟩
  rcases x with ⟨a,b⟩
  constructor
  · intro h
    unfold pairDecode at h
    split at h
    · rename_i a' b' ha hb
      obtain ⟨rfl,rfl⟩ := Option.some.inj h
      exact Prod.ext (Encodable.decode₂_eq_some.mp ha) (Encodable.decode₂_eq_some.mp hb)
    · contradiction
  · intro h
    have ha := congrArg Prod.fst h
    have hb := congrArg Prod.snd h
    simp [pairDecode, Encodable.decode₂_eq_some.mpr ha, Encodable.decode₂_eq_some.mpr hb]

theorem finiteVector1_frame (n : ℕ) : PaddedFrame (finiteVector1V2 (A := A) n) := by
  have hf := paddedCoordinate_frame (fun i : Fin (n+1) => Encodable.decode₂ A i.val)
    (by
      intro i j x hi hj
      exact Fin.ext ((Encodable.decode₂_eq_some.mp hi).symm.trans
        (Encodable.decode₂_eq_some.mp hj)))
  convert hf using 1
  funext i
  simp only [finiteVector1V2, paddedCoordinate]
  cases Encodable.decode₂ A i.val <;> rfl

theorem finiteVector2_frame (n : ℕ) :
    PaddedFrame (finiteVector2V2 (A := A) (B := B) n) := by
  have hf := paddedCoordinate_frame
    (fun i : Fin (n+1) × Fin (n+1) => pairDecode (A := A) (B := B) (i.1.val,i.2.val))
    (by
      intro i j x hi hj
      have h := ((pairDecode_eq_some _ x).mp hi).symm.trans ((pairDecode_eq_some _ x).mp hj)
      exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h)))
  convert hf using 1
  funext i
  simp only [finiteVector2V2, paddedCoordinate, pairDecode]
  cases Encodable.decode₂ A i.1.val <;> cases Encodable.decode₂ B i.2.val <;>
    rfl

theorem finiteVector3_frame (n : ℕ) :
    PaddedFrame (finiteVector3V2 (A := A) (B := B) (C := C) n) := by
  have hf := paddedCoordinate_frame
    (fun i : (Fin (n+1) × Fin (n+1)) × Fin (n+1) =>
      tensorDecode (A := A) (B := B) (C := C) ((i.1.1.val,i.1.2.val),i.2.val))
    (by
      intro i j x hi hj
      have h := ((tensorDecode_eq_some _ x).mp hi).symm.trans ((tensorDecode_eq_some _ x).mp hj)
      exact Prod.ext (Prod.ext (Fin.ext (congrArg (fun z => z.1.1) h))
        (Fin.ext (congrArg (fun z => z.1.2) h))) (Fin.ext (congrArg Prod.snd h)))
  convert hf using 1
  funext i
  simp only [finiteVector3V2, paddedCoordinate, tensorDecode]
  cases Encodable.decode₂ A i.1.1.val <;> cases Encodable.decode₂ B i.1.2.val <;>
    cases Encodable.decode₂ C i.2.val <;> rfl

/-- Every checked tensor frame is orthonormal after discarding its zero slots. -/
def FiniteDecodedFramesStatementV2 (A B C : Type*) [Encodable A] [Encodable B]
    [Encodable C] : Prop :=
  ∀ n, PaddedFrame (finiteVector3V2 (A := A) (B := B) (C := C) n) ∧
    PaddedFrame (finiteVector1V2 (A := B) n) ∧
    PaddedFrame (finiteVector2V2 (A := A) (B := B) n) ∧
    PaddedFrame (finiteVector2V2 (A := B) (B := C) n)

theorem finite_decoded_frames_v2 (A B C : Type*) [Encodable A] [Encodable B] [Encodable C] :
    FiniteDecodedFramesStatementV2 A B C := by
  intro n
  exact ⟨finiteVector3_frame n, finiteVector1_frame n, finiteVector2_frame n, finiteVector2_frame n⟩

end
end SFLean.Full.Entropy.Fix
