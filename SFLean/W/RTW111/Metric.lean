module

public import SFLean.Full.Routes.Core
public import SFLean.Proofs.Surgery.A13

@[expose] public section

namespace SFLean.Full.W.RTW111

open SFLean.Full.Routes

theorem cyclic_distance {n : ℕ} [NeZero n] (a b : ZMod n) :
    min (Nat.dist a.val b.val) (n - Nat.dist a.val b.val) =
      (a - b).valMinAbs.natAbs := by
  rcases le_total b.val a.val with h | h
  · rw [Nat.dist_eq_sub_of_le_right h, ← ZMod.val_sub h,
      ZMod.valMinAbs_natAbs_eq_min]
  · rw [Nat.dist_eq_sub_of_le h, ← ZMod.val_sub h,
      ← ZMod.valMinAbs_natAbs_eq_min, ← neg_sub a b,
      ZMod.natAbs_valMinAbs_neg]

theorem integer_distance (x y : Cell 0) :
    dist x y = SFLean.Surgery.intCellGeom.dist x.coord y.coord := rfl

theorem periodic_distance (n : ℕ) (x y : Cell (n + 1)) :
    dist x y = (SFLean.Surgery.torusCellGeom (n + 1)).dist x.coord y.coord := by
  change Finset.univ.sup (fun i => min (Nat.dist (x.coord i).val (y.coord i).val)
      (n + 1 - Nat.dist (x.coord i).val (y.coord i).val)) =
    Finset.univ.sup (fun i => (x.coord i - y.coord i).valMinAbs.natAbs)
  apply Finset.sup_congr rfl
  intro i _
  exact cyclic_distance (x.coord i) (y.coord i)

theorem distance_self {K : ℕ} (x : Cell K) : dist x x = 0 := by
  cases K with
  | zero => exact SFLean.Surgery.int_cell_geom_laws.1 x.coord
  | succ n => simp [SFLean.Full.Routes.dist, coordDist]

theorem distance_symm {K : ℕ} (x y : Cell K) : dist x y = dist y x := by
  cases K with
  | zero => exact SFLean.Surgery.int_cell_geom_laws.2.1 x.coord y.coord
  | succ n =>
    apply Finset.sup_congr rfl
    intro i _
    simp only [coordDist, Nat.dist_comm]

theorem distance_triangle {K : ℕ} (hK : validPeriod K) (x y z : Cell K) :
    dist x z ≤ dist x y + dist y z := by
  cases K with
  | zero => exact SFLean.Surgery.int_cell_geom_laws.2.2.1 x.coord y.coord z.coord
  | succ n =>
    have hn : 3 ≤ n + 1 := hK.resolve_left (by omega)
    rw [periodic_distance, periodic_distance, periodic_distance]
    exact (SFLean.Surgery.torus_cell_geom_laws (n + 1) hn).2.2.1
      x.coord y.coord z.coord

end SFLean.Full.W.RTW111
