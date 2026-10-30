module

public import SFLean.Full.Routes.Core

@[expose] public section

namespace SFLean.Full.W.RTW113

open SFLean.Full.Routes

theorem cell_dist_self (K : ℕ) (x : Cell K) : Routes.dist x x = 0 := by
  cases K <;> simp [Routes.dist, coordDist]

theorem cell_dist_comm (K : ℕ) (x y : Cell K) : Routes.dist x y = Routes.dist y x := by
  unfold Routes.dist
  congr 1
  funext i
  cases K with
  | zero => dsimp [coordDist]; omega
  | succ k => simp [coordDist, Nat.dist_comm]

theorem circle_triangle (n a b c : ℕ) (ha : a < n) (hb : b < n) (hc : c < n) :
    min (Nat.dist a c) (n - Nat.dist a c) ≤
      min (Nat.dist a b) (n - Nat.dist a b) + min (Nat.dist b c) (n - Nat.dist b c) := by
  unfold Nat.dist
  omega

theorem coord_triangle (K : ℕ) (x y z : Cell K) (i : Fin 3) :
    coordDist x z i ≤ coordDist x y i + coordDist y z i := by
  cases K with
  | zero =>
    change (x.coord i - z.coord i).natAbs ≤
      (x.coord i - y.coord i).natAbs + (y.coord i - z.coord i).natAbs
    calc
      _ = ((x.coord i - y.coord i) + (y.coord i - z.coord i)).natAbs := by
        congr 1
        omega
      _ ≤ _ := Int.natAbs_add_le _ _
  | succ k =>
    exact circle_triangle (k+1) _ _ _ (ZMod.val_lt _) (ZMod.val_lt _) (ZMod.val_lt _)

theorem cell_dist_triangle (K : ℕ) (x y z : Cell K) :
    Routes.dist x z ≤ Routes.dist x y + Routes.dist y z := by
  apply Finset.sup_le
  intro i hi
  exact (coord_triangle K x y z i).trans
    (Nat.add_le_add (Finset.le_sup hi) (Finset.le_sup hi))

end SFLean.Full.W.RTW113
