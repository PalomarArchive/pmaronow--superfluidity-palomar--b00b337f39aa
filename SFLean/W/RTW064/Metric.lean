module

public import SFLean.Full.Routes.ProbabilityNodes
public import Mathlib.Data.ZMod.ValMinAbs

@[expose] public section

noncomputable section
open SFLean.Full.Routes
open scoped BigOperators Classical

namespace SFLean.Full.W.RTW064

theorem coordDist_triangle {K : ℕ} (x y z : Cell K) (i : Fin 3) :
    coordDist x z i ≤ coordDist x y i + coordDist y z i := by
  cases K with
  | zero =>
    change (x.coord i - z.coord i).natAbs ≤
      (x.coord i - y.coord i).natAbs + (y.coord i - z.coord i).natAbs
    have h : x.coord i - z.coord i =
        (x.coord i - y.coord i) + (y.coord i - z.coord i) :=
      (sub_add_sub_cancel _ _ _).symm
    rw [h]
    exact Int.natAbs_add_le _ _
  | succ k =>
    have hx := (x.coord i).val_lt
    have hy := (y.coord i).val_lt
    have hz := (z.coord i).val_lt
    simp only [coordDist, Nat.dist]
    omega

theorem coordDist_symm {K : ℕ} (x y : Cell K) (i : Fin 3) :
    coordDist x y i = coordDist y x i := by
  cases K with
  | zero =>
    change (intCoord x i - intCoord y i).natAbs = (intCoord y i - intCoord x i).natAbs
    rw [← Int.natAbs_neg (intCoord x i - intCoord y i), neg_sub]
  | succ k => simp only [coordDist, Nat.dist_comm]

theorem dist_symm {K : ℕ} (x y : Cell K) : dist x y = dist y x := by
  exact Finset.sup_congr rfl (fun i _ => coordDist_symm x y i)

theorem dist_triangle {K : ℕ} (x y z : Cell K) :
    dist x z ≤ dist x y + dist y z := by
  apply Finset.sup_le
  intro i hi
  exact (coordDist_triangle x y z i).trans
    (Nat.add_le_add (Finset.le_sup (f := coordDist x y) hi)
      (Finset.le_sup (f := coordDist y z) hi))

theorem circle_add_one {K : ℕ} (hK : 2 ≤ K) (a : ZMod K) :
    min (Nat.dist (a+1).val a.val) (K - Nat.dist (a+1).val a.val) ≤ 1 := by
  have : NeZero K := ⟨by omega⟩
  have h1 : (1 : ZMod K).val = 1 := ZMod.val_one'' (by omega)
  have ha := a.val_lt
  by_cases h : a.val + 1 < K
  · rw [ZMod.val_add_of_lt (by simpa only [h1] using h), h1]
    simp only [Nat.dist]
    omega
  · rw [ZMod.val_add_of_le (by simp only [h1]; omega), h1]
    simp only [Nat.dist]
    omega

theorem project_close {K : ℕ} (hK : 2 ≤ K) (x y : Vertex)
    (hxy : ∀ i, |intCoord x i - intCoord y i| ≤ 1) :
    dist (project K x) (project K y) ≤ 1 := by
  apply Finset.sup_le
  intro i _
  have hi := abs_le.mp (hxy i)
  have he : intCoord x i = intCoord y i ∨
      intCoord x i = intCoord y i + 1 ∨ intCoord y i = intCoord x i + 1 := by
    omega
  cases K with
  | zero => omega
  | succ k =>
    rcases he with he | he | he
    · simp [coordDist, project, he]
    · simpa only [coordDist, project, he, Int.cast_add, Int.cast_one] using
        circle_add_one hK (intCoord y i : ZMod (k+1))
    · rw [coordDist_symm]
      simpa only [coordDist, project, he, Int.cast_add, Int.cast_one] using
        circle_add_one hK (intCoord x i : ZMod (k+1))

end SFLean.Full.W.RTW064
