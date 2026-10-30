module

public import SFLean.Full.Routes.Core

@[expose] public section

namespace SFLean.Full.W.RTW116

open SFLean.Full.Routes

lemma circular_triangle (N a b c : ℕ) (ha : a < N) (hb : b < N) (hc : c < N) :
    min (Nat.dist a c) (N - Nat.dist a c) ≤
      min (Nat.dist a b) (N - Nat.dist a b) +
      min (Nat.dist b c) (N - Nat.dist b c) := by
  simp only [Nat.dist]
  omega

lemma cell_dist_self {K : ℕ} (x : Cell K) : Routes.dist x x = 0 := by
  cases K <;> simp [Routes.dist, coordDist]

lemma cell_dist_symm {K : ℕ} (x y : Cell K) : Routes.dist x y = Routes.dist y x := by
  unfold Routes.dist
  congr 1
  funext i
  cases K with
  | zero =>
      change (x.coord i - y.coord i).natAbs = (y.coord i - x.coord i).natAbs
      omega
  | succ k => simp only [coordDist, Nat.dist_comm]

lemma coord_dist_triangle {K : ℕ} (x y z : Cell K) (i : Fin 3) :
    coordDist x z i ≤ coordDist x y i + coordDist y z i := by
  cases K with
  | zero =>
      change (x.coord i - z.coord i).natAbs ≤
        (x.coord i - y.coord i).natAbs + (y.coord i - z.coord i).natAbs
      omega
  | succ k =>
      exact circular_triangle (k+1) _ _ _ (ZMod.val_lt _) (ZMod.val_lt _) (ZMod.val_lt _)

lemma cell_dist_triangle {K : ℕ} (x y z : Cell K) :
    Routes.dist x z ≤ Routes.dist x y + Routes.dist y z := by
  apply Finset.sup_le
  intro i hi
  exact (coord_dist_triangle x y z i).trans
    (Nat.add_le_add (Finset.le_sup hi) (Finset.le_sup hi))

end SFLean.Full.W.RTW116
