module

public import SFLean.W.RTW117.BallCount

@[expose] public section

noncomputable section
open scoped BigOperators Classical

namespace SFLean.Full.W.RTW117

open SFLean.Full.Routes

theorem unitNeighborhood_card {K : ℕ} (hK : validPeriod K)
    (U F : Finset (Cell K)) :
    (F.filter fun x => x ∈ near 1 (U : Set (Cell K))).card ≤ 27 * U.card := by
  have hsub : (F.filter fun x => x ∈ near 1 (U : Set (Cell K))) ⊆
      U.biUnion (fun u => F.filter fun x => dist u x ≤ 1) := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hx).1, by rwa [distance_symm]⟩⟩
  calc
    _ ≤ (U.biUnion (fun u => F.filter fun x => dist u x ≤ 1)).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ u ∈ U, (F.filter fun x => dist u x ≤ 1).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ U, 27 := by
      apply Finset.sum_le_sum
      intro u _
      exact ballCount K hK 1 u _ (fun x hx => (Finset.mem_filter.mp hx).2)
    _ = 27 * U.card := by simp [Nat.mul_comm]

theorem closePairs_card_left {K : ℕ} (hK : validPeriod K)
    (R : ℕ) (A B : Finset (Cell K)) :
    ((A ×ˢ B).filter fun e => Routes.dist e.1 e.2 ≤ R).card ≤ A.card * (2*R+1)^3 := by
  have hsub : ((A ×ˢ B).filter fun e => Routes.dist e.1 e.2 ≤ R) ⊆
      A.biUnion (fun x => (B.filter fun y => dist x y ≤ R).image fun y => (x, y)) := by
    rintro ⟨x, y⟩ h
    obtain ⟨hxy, hd⟩ := Finset.mem_filter.mp h
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr
      ⟨y, Finset.mem_filter.mpr ⟨hy, hd⟩, rfl⟩⟩
  calc
    _ ≤ (A.biUnion (fun x =>
        (B.filter fun y => dist x y ≤ R).image fun y => (x, y))).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ x ∈ A, ((B.filter fun y => dist x y ≤ R).image fun y => (x, y)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ A, (2*R+1)^3 := by
      apply Finset.sum_le_sum
      intro x _
      exact Finset.card_image_le.trans
        (ballCount K hK R x _ (fun y hy => (Finset.mem_filter.mp hy).2))
    _ = A.card * (2*R+1)^3 := by simp

theorem closePairs_card_right {K : ℕ} (hK : validPeriod K)
    (R : ℕ) (A B : Finset (Cell K)) :
    ((A ×ˢ B).filter fun e => Routes.dist e.1 e.2 ≤ R).card ≤ B.card * (2*R+1)^3 := by
  calc
    _ ≤ ((B ×ˢ A).filter fun e => Routes.dist e.1 e.2 ≤ R).card := by
      apply Finset.card_le_card_of_injOn Prod.swap
      · rintro ⟨x, y⟩ h
        obtain ⟨hxy, hd⟩ := Finset.mem_filter.mp h
        obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, hx⟩,
          by rwa [distance_symm]⟩
      · intro p _ q _ h
        exact Prod.swap_injective h
    _ ≤ B.card * (2*R+1)^3 := closePairs_card_left hK R B A

theorem NeighborhoodChargeStatement_holds :
    SFLean.Full.Routes.NeighborhoodChargeStatement := by
  intro K hK R U γ γ' _ _
  let A := γ.toFinset
  let B := γ'.toFinset
  let N := fun F : Finset (Cell K) => F.filter fun x => x ∈ near 1 (U : Set (Cell K))
  let L := ((N A) ×ˢ B).filter fun e => Routes.dist e.1 e.2 ≤ R
  let H := (A ×ˢ (N B)).filter fun e => Routes.dist e.1 e.2 ≤ R
  have hsub : ((A ×ˢ B).filter fun e =>
      Routes.dist e.1 e.2 ≤ R ∧
        (e.1 ∈ near 1 (U : Set (Cell K)) ∨ e.2 ∈ near 1 (U : Set (Cell K)))) ⊆ L ∪ H := by
    rintro ⟨x, y⟩ h
    obtain ⟨hxy, hd, hn⟩ := Finset.mem_filter.mp h
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    rcases hn with hn | hn
    · apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hx, hn⟩, hy⟩, hd⟩
    · apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hx, Finset.mem_filter.mpr ⟨hy, hn⟩⟩, hd⟩
  calc
    _ ≤ (L ∪ H).card := Finset.card_le_card hsub
    _ ≤ L.card + H.card := Finset.card_union_le _ _
    _ ≤ (N A).card * (2*R+1)^3 + (N B).card * (2*R+1)^3 :=
      Nat.add_le_add (closePairs_card_left hK R (N A) B)
        (closePairs_card_right hK R A (N B))
    _ ≤ (27*U.card) * (2*R+1)^3 + (27*U.card) * (2*R+1)^3 :=
      Nat.add_le_add
        (Nat.mul_le_mul_right _ (unitNeighborhood_card hK U A))
        (Nat.mul_le_mul_right _ (unitNeighborhood_card hK U B))
    _ = 54*(2*R+1)^3*U.card := by ring

end SFLean.Full.W.RTW117
