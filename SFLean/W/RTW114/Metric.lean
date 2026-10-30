module

public import SFLean.Full.Routes.Core

@[expose] public section

namespace SFLean.Full.W.RTW114

open SFLean.Full.Routes

theorem dist_self {K : ℕ} (x : Cell K) : dist x x = 0 := by
  cases K <;> simp [Routes.dist, coordDist]

theorem dist_symm {K : ℕ} (x y : Cell K) : dist x y = dist y x := by
  apply Finset.sup_congr rfl
  intro i _
  cases K with
  | zero =>
      exact (show ∀ a b : ℤ, (a - b).natAbs = (b - a).natAbs from by
        intro a b
        rw [← Int.natAbs_neg (a - b), neg_sub]) (x.coord i) (y.coord i)
  | succ k => simp [coordDist, Nat.dist_comm]

theorem coordDist_triangle {K : ℕ} (x y z : Cell K) (i : Fin 3) :
    coordDist x z i ≤ coordDist x y i + coordDist y z i := by
  cases K with
  | zero =>
      exact (show ∀ a b c : ℤ, (a - c).natAbs ≤
          (a - b).natAbs + (b - c).natAbs from by
        intro a b c
        have h : a - c = (a - b) + (b - c) := by omega
        rw [h]
        exact Int.natAbs_add_le _ _) (x.coord i) (y.coord i) (z.coord i)
  | succ k =>
      have hx := (x.coord i).val_lt
      have hy := (y.coord i).val_lt
      have hz := (z.coord i).val_lt
      simp only [coordDist, Nat.dist]
      omega

theorem dist_triangle {K : ℕ} (x y z : Cell K) :
    dist x z ≤ dist x y + dist y z := by
  apply Finset.sup_le
  intro i hi
  exact (coordDist_triangle x y z i).trans
    (Nat.add_le_add (Finset.le_sup hi) (Finset.le_sup hi))

end SFLean.Full.W.RTW114
