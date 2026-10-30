module

public import SFLean.Full.Routes.GeometryNodes
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.List.Chain
public import Mathlib.Tactic.Abel

@[expose] public section

noncomputable section
open scoped BigOperators Classical

namespace SFLean.Full.W.RTW038

open SFLean.Full.Routes

theorem coordinate_displacement {K r : ℕ} (x y : Cell K) (i : Fin 3)
    (h : coordDist x y i ≤ r) :
    ∃ d : ℤ, -(r : ℤ) ≤ d ∧ d ≤ r ∧ y.coord i = x.coord i + (d : ZMod K) := by
  cases K with
  | zero =>
      refine ⟨y.coord i - x.coord i, ?_, ?_, ?_⟩
      · simp only [coordDist] at h
        omega
      · simp only [coordDist] at h
        omega
      · change y.coord i = x.coord i + (y.coord i - x.coord i)
        abel
  | succ k =>
      let : NeZero (k + 1) := ⟨by omega⟩
      have hx := (x.coord i).val_lt
      have hy := (y.coord i).val_lt
      change min (Nat.dist (x.coord i).val (y.coord i).val)
        (k + 1 - Nat.dist (x.coord i).val (y.coord i).val) ≤ r at h
      by_cases hxy : (x.coord i).val ≤ (y.coord i).val
      · rw [Nat.dist_eq_sub_of_le hxy] at h
        by_cases hnear : (y.coord i).val - (x.coord i).val ≤ r
        · refine ⟨(y.coord i).val - (x.coord i).val, by omega, by omega, ?_⟩
          simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
          abel
        · refine ⟨(y.coord i).val - (x.coord i).val - (k + 1 : ℕ),
            by omega, by omega, ?_⟩
          simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_self,
            ZMod.natCast_zmod_val, sub_zero]
          abel
      · have hyx : (y.coord i).val ≤ (x.coord i).val := by omega
        rw [Nat.dist_eq_sub_of_le_right hyx] at h
        by_cases hnear : (x.coord i).val - (y.coord i).val ≤ r
        · refine ⟨(y.coord i).val - (x.coord i).val, by omega, by omega, ?_⟩
          simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
          abel
        · refine ⟨(y.coord i).val - (x.coord i).val + (k + 1 : ℕ),
            by omega, by omega, ?_⟩
          simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, ZMod.natCast_self,
            ZMod.natCast_zmod_val, add_zero]
          abel

def stepCells {K : ℕ} (r : ℕ) (x : Cell K) : Finset (Cell K) :=
  (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(r : ℤ)) r).image
    (fun d => ⟨fun i => x.coord i + (d i : ZMod K)⟩)

theorem stepCells_card {K : ℕ} (r : ℕ) (x : Cell K) :
    (stepCells r x).card ≤ (2 * r + 1) ^ 3 := by
  have hc : (Finset.Icc (-(r : ℤ)) (r : ℤ)).card = 2 * r + 1 := by
    rw [Int.card_Icc]
    omega
  exact Finset.card_image_le.trans (by simp [Fintype.card_piFinset, hc])

theorem mem_stepCells {K r : ℕ} {x y : Cell K} (h : Routes.dist x y ≤ r) :
    y ∈ stepCells r x := by
  have hi (i : Fin 3) : coordDist x y i ≤ r :=
    (Finset.le_sup (f := coordDist x y) (Finset.mem_univ i)).trans h
  choose d hdlo hdhi hdeq using fun i => coordinate_displacement x y i (hi i)
  refine Finset.mem_image.mpr ⟨d, Fintype.mem_piFinset.mpr
    (fun i => Finset.mem_Icc.mpr ⟨hdlo i, hdhi i⟩), ?_⟩
  congr 1
  funext i
  exact (hdeq i).symm

def walkLists {K : ℕ} (r : ℕ) : ℕ → Cell K → Finset (List (Cell K))
  | 0, x => {[x]}
  | n + 1, x => (stepCells r x).biUnion fun y => (walkLists r n y).image (List.cons x)

theorem walkLists_card {K : ℕ} (r n : ℕ) (x : Cell K) :
    (walkLists r n x).card ≤ ((2 * r + 1) ^ 3) ^ n := by
  induction n generalizing x with
  | zero => simp [walkLists]
  | succ n ih =>
      calc
        _ ≤ ∑ y ∈ stepCells r x, ((walkLists r n y).image (List.cons x)).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ y ∈ stepCells r x, ((2 * r + 1) ^ 3) ^ n :=
          Finset.sum_le_sum fun y _ => Finset.card_image_le.trans (ih y)
        _ = (stepCells r x).card * ((2 * r + 1) ^ 3) ^ n := by simp
        _ ≤ (2 * r + 1) ^ 3 * ((2 * r + 1) ^ 3) ^ n :=
          Nat.mul_le_mul_right _ (stepCells_card r x)
        _ = ((2 * r + 1) ^ 3) ^ (n + 1) := by rw [pow_succ _ n, Nat.mul_comm]

theorem mem_walkLists {K r n : ℕ} {x : Cell K} {W : List (Cell K)}
    (hhead : W.head? = some x) (hchain : W.IsChain (rangeAdj r))
    (hlen : W.length = n + 1) : W ∈ walkLists r n x := by
  induction n generalizing x W with
  | zero =>
      cases W with
      | nil => simp at hhead
      | cons a L =>
          have ha : a = x := Option.some.inj hhead
          have hL : L = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
          subst a
          subst L
          simp [walkLists]
  | succ n ih =>
      cases W with
      | nil => simp at hhead
      | cons a L =>
          have ha : a = x := Option.some.inj hhead
          subst a
          cases L with
          | nil => simp at hlen
          | cons b U =>
              have hab := (List.isChain_cons_cons.mp hchain).1
              have hU := (List.isChain_cons_cons.mp hchain).2
              refine Finset.mem_biUnion.mpr ⟨b, mem_stepCells hab.2, ?_⟩
              exact Finset.mem_image.mpr ⟨b :: U, ih rfl hU (by simpa using hlen), rfl⟩

end SFLean.Full.W.RTW038
