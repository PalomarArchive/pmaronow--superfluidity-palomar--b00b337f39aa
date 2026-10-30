module

public import SFLean.Statements.Surgery.Nodes
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Interval

@[expose] public section

/-!
# Concrete lattice geometry for Lemma 7.8, Step 1

Source: `06-surgery.tex`, lines 317–322, especially the cell-ball bound.
The integer cube and the periodic cube use their frozen maximum distances.
No additional hypotheses are used in the node theorem.
-/

noncomputable section
open Finset
open scoped Classical

namespace SFLean.Surgery

private theorem a13_natAbs_sub_symm (a b : ℤ) : (a-b).natAbs = (b-a).natAbs := by
  rw [← Int.natAbs_neg (a-b), neg_sub]

private theorem a13_sup_triangle {α : Type*} (d : α → α → ℕ)
    (hd : ∀ a b c, d a c ≤ d a b + d b c) (x y z : Fin 3 → α) :
    univ.sup (fun k => d (x k) (z k)) ≤
      univ.sup (fun k => d (x k) (y k)) + univ.sup (fun k => d (y k) (z k)) := by
  apply Finset.sup_le
  intro k hk
  exact (hd (x k) (y k) (z k)).trans
    (Nat.add_le_add (Finset.le_sup (f := fun k => d (x k) (y k)) hk)
      (Finset.le_sup (f := fun k => d (y k) (z k)) hk))

private theorem a13_sup_one (f : Fin 3 → ℕ) (k : Fin 3) (hk : f k = 1)
    (hrest : ∀ l, l ≠ k → f l = 0) : univ.sup f = 1 := by
  apply le_antisymm
  · apply Finset.sup_le
    intro l _
    by_cases h : l = k
    · simp [h, hk]
    · simp [hrest l h]
  · exact hk ▸ Finset.le_sup (Finset.mem_univ k)

/-- The six frozen geometry laws on integer triples. -/
theorem int_cell_geom_laws : GeomLaws intCellGeom := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp [intCellGeom]
  · intro x y
    change univ.sup (fun k => (x k-y k).natAbs) =
      univ.sup (fun k => (y k-x k).natAbs)
    apply Finset.sup_congr rfl
    intro k _
    exact a13_natAbs_sub_symm (x k) (y k)
  · exact a13_sup_triangle (fun a b : ℤ => (a-b).natAbs) (by
      intro a b c
      have h : a-c = (a-b)+(b-c) := by omega
      rw [h]
      exact Int.natAbs_add_le _ _)
  · intro x y h
    obtain ⟨k, hk, hrest⟩ := h
    change univ.sup (fun k => (x k-y k).natAbs) = 1
    exact a13_sup_one _ k hk (by intro l hl; simp [hrest l hl])
  · intro x y h
    obtain ⟨k, hk, hrest⟩ := h
    refine ⟨k, ?_, fun l hl => (hrest l hl).symm⟩
    rw [a13_natAbs_sub_symm]
    exact hk
  · intro x y
    constructor
    · intro h
      funext k
      have hk := Finset.le_sup (s := univ) (f := fun k => (x k-y k).natAbs)
        (Finset.mem_univ k)
      change univ.sup (fun k => (x k-y k).natAbs) = 0 at h
      rw [h] at hk
      have hz : (x k-y k).natAbs = 0 := by omega
      exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp hz)
    · rintro rfl
      simp [intCellGeom]

private theorem a13_int_cube_bound {α : Type*} (s : Finset α) (R : ℕ)
    (f : α → Fin 3 → ℤ) (hf : Set.InjOn f ↑s)
    (hR : ∀ y ∈ s, ∀ k, (f y k).natAbs ≤ R) : s.card ≤ (2*R+1)^3 := by
  let cube := Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(R : ℤ)) (R : ℤ)
  have hcard : cube.card = (2*R+1)^3 := by
    rw [Fintype.card_piFinset_const, Int.card_Icc]
    have h : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2*R+1 := by omega
    rw [h]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn f ?_ hf
  intro y hy
  apply Fintype.mem_piFinset.mpr
  intro k
  apply Finset.mem_Icc.mpr
  have h := hR y hy k
  omega

/-- Every finite integer-lattice ball has at most `(2*R+1)^3` cells. -/
theorem int_cell_ball_bound (R : ℕ) : BallBound intCellGeom R ((2*R+1)^3) := by
  intro x s hs
  apply a13_int_cube_bound s R (fun y k => x k-y k)
  · intro y _ z _ h
    funext k
    have hk := congrFun h k
    change x k-y k = x k-z k at hk
    omega
  · intro y hy k
    have hyR := hs y hy
    change univ.sup (fun k => (x k-y k).natAbs) ≤ R at hyR
    exact (Finset.le_sup (f := fun k => (x k-y k).natAbs)
      (Finset.mem_univ k)).trans hyR

private theorem a13_torus_sub_symm (K : ℕ) (a b : ZMod K) :
    (a-b).valMinAbs.natAbs = (b-a).valMinAbs.natAbs := by
  rw [← ZMod.natAbs_valMinAbs_neg (a-b), neg_sub]

private theorem a13_torus_one (K : ℕ) (hK : 3 ≤ K) :
    (1 : ZMod K).valMinAbs.natAbs = 1 := by
  have hhalf : 1 ≤ K / 2 := by omega
  have h := ZMod.valMinAbs_natCast_of_le_half hhalf
  simpa using congrArg Int.natAbs h

/-- The six frozen periodic geometry laws for `K ≥ 3`. -/
theorem torus_cell_geom_laws (K : ℕ) (hK : 3 ≤ K) : GeomLaws (torusCellGeom K) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp [torusCellGeom]
  · intro x y
    change univ.sup (fun k => (x k-y k).valMinAbs.natAbs) =
      univ.sup (fun k => (y k-x k).valMinAbs.natAbs)
    apply Finset.sup_congr rfl
    intro k _
    exact a13_torus_sub_symm K (x k) (y k)
  · apply a13_sup_triangle (fun a b : ZMod K => (a-b).valMinAbs.natAbs)
    intro a b c
    have h : a-c = (a-b)+(b-c) := by abel
    rw [h]
    exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)
  · intro x y h
    obtain ⟨k, hk, hrest⟩ := h
    change univ.sup (fun k => (x k-y k).valMinAbs.natAbs) = 1
    apply a13_sup_one _ k
    · rcases hk with hk | hk
      · rw [hk]
        exact a13_torus_one K hK
      · rw [hk, ZMod.natAbs_valMinAbs_neg]
        exact a13_torus_one K hK
    · intro l hl
      simp [hrest l hl]
  · intro x y h
    obtain ⟨k, hk, hrest⟩ := h
    refine ⟨k, ?_, fun l hl => (hrest l hl).symm⟩
    have hneg : y k-x k = -(x k-y k) := by abel
    rw [hneg]
    rcases hk with hk | hk
    · exact Or.inr (by rw [hk])
    · exact Or.inl (by rw [hk, neg_neg])
  · intro x y
    constructor
    · intro h
      funext k
      have hk := Finset.le_sup (s := univ)
        (f := fun k => (x k-y k).valMinAbs.natAbs) (Finset.mem_univ k)
      change univ.sup (fun k => (x k-y k).valMinAbs.natAbs) = 0 at h
      rw [h] at hk
      have hz : (x k-y k).valMinAbs.natAbs = 0 := by omega
      exact sub_eq_zero.mp ((ZMod.valMinAbs_eq_zero _).mp (Int.natAbs_eq_zero.mp hz))
    · rintro rfl
      simp [torusCellGeom]

/-- Minimum absolute representatives inject a periodic ball into the integer cube. -/
theorem torus_cell_ball_bound (K R : ℕ) :
    BallBound (torusCellGeom K) R ((2*R+1)^3) := by
  intro x s hs
  apply a13_int_cube_bound s R (fun y k => (x k-y k).valMinAbs)
  · intro y _ z _ h
    funext k
    exact sub_right_injective (ZMod.injective_valMinAbs (congrFun h k))
  · intro y hy k
    have hyR := hs y hy
    change univ.sup (fun k => (x k-y k).valMinAbs.natAbs) ≤ R at hyR
    exact (Finset.le_sup (f := fun k => (x k-y k).valMinAbs.natAbs)
      (Finset.mem_univ k)).trans hyR

/-- The complete optional concrete-lattice bridge for Lemma 7.8, Step 1. -/
theorem node_a13 : NodeA13Statement := by
  exact ⟨int_cell_geom_laws, int_cell_ball_bound, fun K hK =>
    ⟨torus_cell_geom_laws K hK, torus_cell_ball_bound K⟩⟩

end SFLean.Surgery
