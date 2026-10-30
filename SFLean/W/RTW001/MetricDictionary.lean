module

public import SFLean.Full.Routes.ConsumerBridge

@[expose] public section

noncomputable section
open scoped Classical

namespace SFLean.Full.W.RTW001

open SFLean.Full.Routes

theorem zmod_coord_distance {K : ℕ} [NeZero K] (a b : ZMod K) :
    min (Nat.dist a.val b.val) (K - Nat.dist a.val b.val) =
      (a - b).valMinAbs.natAbs := by
  have ordered (u v : ZMod K) (h : v.val ≤ u.val) :
      min (Nat.dist u.val v.val) (K - Nat.dist u.val v.val) =
        (u - v).valMinAbs.natAbs := by
    rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_sub h, Nat.dist_comm,
      Nat.dist_eq_sub_of_le h]
  rcases le_total b.val a.val with h | h
  · exact ordered a b h
  · rw [Nat.dist_comm, ← ZMod.natAbs_valMinAbs_neg (a - b), neg_sub]
    exact ordered b a h

theorem coordDist_eq_minAbs {K : ℕ} (x y : Cell K) (i : Fin 3) :
    coordDist x y i = (x.coord i - y.coord i).valMinAbs.natAbs := by
  cases K with
  | zero => rfl
  | succ k => exact zmod_coord_distance _ _

theorem dist_eq_minAbs {K : ℕ} (x y : Cell K) :
    dist x y = Finset.univ.sup (fun i => (x.coord i - y.coord i).valMinAbs.natAbs) := by
  unfold SFLean.Full.Routes.dist
  exact Finset.sup_congr rfl (fun i _ => coordDist_eq_minAbs x y i)

theorem periodic_coord_face {K : ℕ} (hK : 3 ≤ K) (a b : ZMod K) :
    (a - b).valMinAbs.natAbs = 1 ↔ a - b = 1 ∨ a - b = -1 := by
  have hone : (1 : ZMod K).valMinAbs.natAbs = 1 := by
    have hhalf : 1 ≤ K / 2 := by omega
    simpa using congrArg Int.natAbs (ZMod.valMinAbs_natCast_of_le_half hhalf)
  rw [← hone, ZMod.natAbs_valMinAbs_eq_natAbs_valMinAbs]

theorem MetricDictionaryStatement_holds : SFLean.Full.Routes.MetricDictionaryStatement := by
  constructor
  · intro x y
    exact ⟨rfl, Iff.rfl⟩
  · intro K hK x y
    constructor
    · exact dist_eq_minAbs x y
    · change (∃ i, coordDist x y i = 1 ∧ ∀ j, j ≠ i → x.coord j = y.coord j) ↔
        ∃ i, (x.coord i - y.coord i = 1 ∨ x.coord i - y.coord i = -1) ∧
          ∀ j, j ≠ i → x.coord j = y.coord j
      simp only [coordDist_eq_minAbs, periodic_coord_face hK]

theorem concrete_dist_symm {K : ℕ} (x y : Cell K) : dist x y = dist y x := by
  rw [dist_eq_minAbs, dist_eq_minAbs]
  apply Finset.sup_congr rfl
  intro i _
  rw [← ZMod.natAbs_valMinAbs_neg (x.coord i - y.coord i), neg_sub]

theorem concrete_dist_zero_iff {K : ℕ} (x y : Cell K) : dist x y = 0 ↔ x = y := by
  constructor
  · intro h
    apply (cellEquiv K).injective
    funext i
    have hi := Finset.le_sup (s := Finset.univ)
      (f := fun i => (x.coord i - y.coord i).valMinAbs.natAbs) (Finset.mem_univ i)
    rw [← dist_eq_minAbs, h] at hi
    exact sub_eq_zero.mp ((ZMod.valMinAbs_eq_zero _).mp
      (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hi)))
  · rintro rfl
    simp [dist_eq_minAbs]

end SFLean.Full.W.RTW001
