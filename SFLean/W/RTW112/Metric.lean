module

public import SFLean.Full.Routes.Core

@[expose] public section

namespace SFLean.Full.W.RTW112

open SFLean.Full.Routes

theorem cyclic_triangle (n a b c : ℕ) (ha : a < n) (hb : b < n) (hc : c < n) :
    min (Nat.dist a c) (n - Nat.dist a c) ≤
      min (Nat.dist a b) (n - Nat.dist a b) +
        min (Nat.dist b c) (n - Nat.dist b c) := by
  simp only [Nat.dist]
  omega

theorem coord_triangle {K : ℕ} (x y z : Cell K) (i : Fin 3) :
    coordDist x z i ≤ coordDist x y i + coordDist y z i := by
  cases K with
  | zero =>
      simp only [coordDist]
      omega
  | succ k =>
      exact cyclic_triangle (k + 1) _ _ _
        (ZMod.val_lt _) (ZMod.val_lt _) (ZMod.val_lt _)

theorem dist_self {K : ℕ} (x : Cell K) : dist x x = 0 := by
  cases K <;> simp [SFLean.Full.Routes.dist, coordDist]

theorem dist_comm {K : ℕ} (x y : Cell K) : dist x y = dist y x := by
  unfold SFLean.Full.Routes.dist
  apply Finset.sup_congr rfl
  intro i _
  cases K with
  | zero => simp only [coordDist]; omega
  | succ k => simp [coordDist, Nat.dist_comm]

theorem dist_triangle {K : ℕ} (x y z : Cell K) :
    dist x z ≤ dist x y + dist y z := by
  apply Finset.sup_le
  intro i hi
  exact (coord_triangle x y z i).trans
    (Nat.add_le_add (Finset.le_sup hi) (Finset.le_sup hi))

end SFLean.Full.W.RTW112
