module

public import SFLean.W.F2ENT002.Slices
public import Mathlib.Data.Finset.Preimage

@[expose] public section

namespace SFLean.Full.W.F2ENT002
noncomputable section
open SFLean.Full.Entropy
open scoped BigOperators Topology ComplexOrder Classical
open Filter ContinuousLinearMap InnerProductSpace

variable (X : Type*) [Encodable X]

def encodedSet (n : ℕ) : Finset X :=
  (Finset.range (n+1)).preimage Encodable.encode Encodable.encode_injective.injOn

@[simp] theorem mem_encodedSet (n : ℕ) (x : X) :
    x ∈ encodedSet X n ↔ Encodable.encode x < n+1 := by
  simp [encodedSet]

theorem encodedSet_mono : Monotone (encodedSet X) := by
  intro n m h x hx
  simp only [mem_encodedSet] at hx ⊢
  omega

theorem encodedSet_tendsto : Tendsto (encodedSet X) atTop atTop := by
  apply tendsto_atTop_finset_of_monotone (encodedSet_mono X)
  intro x
  exact ⟨Encodable.encode x, by simp⟩

variable {X}

theorem sum_decode {M : Type*} [AddCommMonoid M] (n : ℕ) (f : X → M) :
    (∑ i : Fin (n+1), (Encodable.decode₂ X i.val).elim 0 f) =
      ∑ x ∈ encodedSet X n, f x := by
  have hd : ∀ i ∈ Finset.range (n+1), i ∉ Set.range (Encodable.encode (α := X)) →
      (Encodable.decode₂ X i).elim 0 f = 0 := by
    intro i hi hir
    cases he : Encodable.decode₂ X i with
    | none => simp [he]
    | some x => exact (hir ⟨x, Encodable.decode₂_eq_some.mp he⟩).elim
  calc
    _ = ∑ i ∈ Finset.range (n+1), (Encodable.decode₂ X i).elim 0 f :=
      Fin.sum_univ_eq_sum_range (fun i => (Encodable.decode₂ X i).elim 0 f) (n+1)
    _ = _ := by
      have hh := Finset.sum_preimage Encodable.encode (Finset.range (n+1))
        Encodable.encode_injective.injOn (fun i => (Encodable.decode₂ X i).elim 0 f) hd
      simpa only [encodedSet, Encodable.decode₂_encode, Option.elim_some] using hh.symm

theorem product_tendsto {U V : Type*} (s : ℕ → Finset U) (r : ℕ → Finset V)
    (hs : Tendsto s atTop atTop) (hr : Tendsto r atTop atTop) :
    Tendsto (fun n => s n ×ˢ r n) atTop atTop := by
  apply tendsto_atTop.2
  intro t
  filter_upwards [hs.eventually (eventually_ge_atTop (t.image Prod.fst)),
    hr.eventually (eventually_ge_atTop (t.image Prod.snd))] with n hn hm
  intro x hx
  exact Finset.mem_product.mpr ⟨hn (Finset.mem_image_of_mem _ hx),
    hm (Finset.mem_image_of_mem _ hx)⟩

theorem sum_vector1 {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : Hilbert X → M) (hf : f 0 = 0) :
    (∑ i, f (Fix.finiteVector1V2 n i)) = ∑ x ∈ encodedSet X n, f (coordinateBasis X x) := by
  rw [← sum_decode n (fun x => f (coordinateBasis X x))]
  apply Finset.sum_congr rfl
  intro i hi
  cases h : Encodable.decode₂ X i.val <;> simp [Fix.finiteVector1V2, h, hf]

theorem sum_vector2 {A B M : Type*} [Encodable A] [Encodable B] [AddCommMonoid M]
    (n : ℕ) (f : Hilbert (A × B) → M) (hf : f 0 = 0) :
    (∑ i, f (Fix.finiteVector2V2 n i)) =
      ∑ a ∈ encodedSet A n, ∑ b ∈ encodedSet B n, f (coordinateBasis (A × B) (a,b)) := by
  rw [Fintype.sum_prod_type, ← sum_decode n
    (fun a => ∑ b ∈ encodedSet B n, f (coordinateBasis (A × B) (a,b)))]
  apply Finset.sum_congr rfl
  intro i hi
  cases ha : Encodable.decode₂ A i.val with
  | none => simp [Fix.finiteVector2V2, ha, hf]
  | some a =>
    simp only [ha, Option.elim_some]
    rw [← sum_decode n (fun b => f (coordinateBasis (A × B) (a,b)))]
    apply Finset.sum_congr rfl
    intro j hj
    cases hb : Encodable.decode₂ B j.val <;> simp [Fix.finiteVector2V2, ha, hb, hf]

theorem sum_vector3 {A B C M : Type*} [Encodable A] [Encodable B] [Encodable C]
    [AddCommMonoid M] (n : ℕ) (f : Hilbert ((A × B) × C) → M) (hf : f 0 = 0) :
    (∑ i, f (Fix.finiteVector3V2 n i)) = ∑ a ∈ encodedSet A n,
      ∑ b ∈ encodedSet B n, ∑ c ∈ encodedSet C n, f (coordinateBasis _ ((a,b),c)) := by
  simp only [Fintype.sum_prod_type]
  rw [← sum_decode n (fun a => ∑ b ∈ encodedSet B n,
    ∑ c ∈ encodedSet C n, f (coordinateBasis _ ((a,b),c)))]
  apply Finset.sum_congr rfl
  intro i hi
  cases ha : Encodable.decode₂ A i.val with
  | none => simp [Fix.finiteVector3V2, ha, hf]
  | some a =>
    simp only [ha, Option.elim_some]
    rw [← sum_decode n (fun b => ∑ c ∈ encodedSet C n, f (coordinateBasis _ ((a,b),c)))]
    apply Finset.sum_congr rfl
    intro j hj
    cases hb : Encodable.decode₂ B j.val with
    | none => simp [Fix.finiteVector3V2, ha, hb, hf]
    | some b =>
      simp only [hb, Option.elim_some]
      rw [← sum_decode n (fun c => f (coordinateBasis _ ((a,b),c)))]
      apply Finset.sum_congr rfl
      intro k hk
      cases hc : Encodable.decode₂ C k.val <;> simp [Fix.finiteVector3V2, ha, hb, hc, hf]

theorem embed_gram_eq {d U : Type*} [Fintype d] (v : d → Hilbert U) (T : Operator U) :
    embedMatrix v (fun i j => inner ℂ (v i) (T (v j))) =
      (∑ i, rankOne ℂ (v i) (v i)) * T * (∑ i, rankOne ℂ (v i) (v i)) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [embedMatrix, ContinuousLinearMap.mul_apply, sum_apply, smul_apply, rankOne_apply,
    map_sum, map_smul, inner_sum, inner_smul_right, Finset.sum_smul, Finset.smul_sum, smul_smul]
  simp only [mul_comm]
  rw [Finset.sum_comm]

theorem frameProjection1 (n : ℕ) :
    (∑ i, rankOne ℂ (Fix.finiteVector1V2 (A := X) n i) (Fix.finiteVector1V2 n i)) =
      coordinateProjection (encodedSet X n) := by
  rw [sum_vector1 n (fun v => rankOne ℂ v v) (by simp)]
  rfl

theorem frameProjection2 {A B : Type*} [Encodable A] [Encodable B] (n : ℕ) :
    (∑ i, rankOne ℂ (Fix.finiteVector2V2 (A := A) (B := B) n i) (Fix.finiteVector2V2 n i)) =
      coordinateProjection (encodedSet A n ×ˢ encodedSet B n) := by
  rw [sum_vector2 n (fun v => rankOne ℂ v v) (by simp)]
  simp only [coordinateProjection, Finset.sum_product]

theorem frameProjection3 {A B C : Type*} [Encodable A] [Encodable B] [Encodable C] (n : ℕ) :
    (∑ i, rankOne ℂ (Fix.finiteVector3V2 (A := A) (B := B) (C := C) n i)
      (Fix.finiteVector3V2 n i)) = coordinateProjection
        ((encodedSet A n ×ˢ encodedSet B n) ×ˢ encodedSet C n) := by
  rw [sum_vector3 n (fun v => rankOne ℂ v v) (by simp)]
  simp only [coordinateProjection, Finset.sum_product]

end
end SFLean.Full.W.F2ENT002
