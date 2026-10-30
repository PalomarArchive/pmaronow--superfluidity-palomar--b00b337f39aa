module

public import SFLean.Full.Routes.GeometryNodes

@[expose] public section

namespace SFLean.Full.W.RTW019

open SFLean.Full.Routes

theorem cyclic_triangle (K a b c : ℕ) (ha : a < K) (hb : b < K) (hc : c < K) :
    min (Nat.dist a c) (K - Nat.dist a c) ≤
      min (Nat.dist a b) (K - Nat.dist a b) +
        min (Nat.dist b c) (K - Nat.dist b c) := by
  unfold Nat.dist
  omega

theorem coordDist_self {K : ℕ} (x : Cell K) (i : Fin 3) : coordDist x x i = 0 := by
  cases K <;> simp [coordDist]

theorem coordDist_symm {K : ℕ} (x y : Cell K) (i : Fin 3) :
    coordDist x y i = coordDist y x i := by
  cases K with
  | zero =>
    change (x.coord i - y.coord i : ℤ).natAbs = (y.coord i - x.coord i : ℤ).natAbs
    omega
  | succ k => simp only [coordDist, Nat.dist_comm]

theorem coordDist_triangle {K : ℕ} (x y z : Cell K) (i : Fin 3) :
    coordDist x z i ≤ coordDist x y i + coordDist y z i := by
  cases K with
  | zero =>
    change (x.coord i - z.coord i : ℤ).natAbs ≤
      (x.coord i - y.coord i : ℤ).natAbs + (y.coord i - z.coord i : ℤ).natAbs
    omega
  | succ k =>
    exact cyclic_triangle (k + 1) _ _ _
      (x.coord i).val_lt (y.coord i).val_lt (z.coord i).val_lt

theorem coordDist_eq_zero_iff {K : ℕ} (x y : Cell K) (i : Fin 3) :
    coordDist x y i = 0 ↔ x.coord i = y.coord i := by
  cases K with
  | zero =>
    change (x.coord i - y.coord i : ℤ).natAbs = 0 ↔ x.coord i = y.coord i
    exact Int.natAbs_eq_zero.trans sub_eq_zero
  | succ k =>
    have hx := (x.coord i).val_lt
    have hy := (y.coord i).val_lt
    constructor
    · intro h
      apply ZMod.val_injective (k + 1)
      change min (Nat.dist (x.coord i).val (y.coord i).val) _ = 0 at h
      unfold Nat.dist at h
      omega
    · intro h
      simp [coordDist, h]

theorem coordDist_le_dist {K : ℕ} (x y : Cell K) (i : Fin 3) :
    coordDist x y i ≤ dist x y :=
  Finset.le_sup (Finset.mem_univ i)

theorem dist_self {K : ℕ} (x : Cell K) : dist x x = 0 := by
  simp [SFLean.Full.Routes.dist, coordDist_self]

theorem dist_symm {K : ℕ} (x y : Cell K) : dist x y = dist y x := by
  unfold SFLean.Full.Routes.dist
  congr 1
  exact funext (coordDist_symm x y)

theorem dist_triangle {K : ℕ} (x y z : Cell K) :
    dist x z ≤ dist x y + dist y z := by
  apply Finset.sup_le
  intro i _
  exact (coordDist_triangle x y z i).trans
    (Nat.add_le_add (coordDist_le_dist x y i) (coordDist_le_dist y z i))

theorem dist_eq_zero_iff {K : ℕ} (x y : Cell K) : dist x y = 0 ↔ x = y := by
  constructor
  · intro h
    have hcoord : x.coord = y.coord := by
      funext i
      apply (coordDist_eq_zero_iff x y i).mp
      have hi := coordDist_le_dist x y i
      omega
    cases x
    cases y
    cases hcoord
    rfl
  · rintro rfl
    exact dist_self x

theorem face_dist_and_symm {K : ℕ} (x y : Cell K) (h : face x y) :
    dist x y = 1 ∧ face y x := by
  obtain ⟨i, hi, hrest⟩ := h
  constructor
  · apply Nat.le_antisymm
    · apply Finset.sup_le
      intro j _
      by_cases hj : j = i
      · exact (hj ▸ hi).le
      · rw [(coordDist_eq_zero_iff x y j).mpr (hrest j hj)]
        exact Nat.zero_le 1
    · simpa [hi] using coordDist_le_dist x y i
  · refine ⟨i, ?_, fun j hj => (hrest j hj).symm⟩
    rw [coordDist_symm y x, hi]

theorem metricLaws_all (K : ℕ) : metricLaws K :=
  ⟨dist_self, dist_symm, dist_triangle, dist_eq_zero_iff, face_dist_and_symm⟩

theorem IntegerMetricStatement_holds : SFLean.Full.Routes.IntegerMetricStatement :=
  metricLaws_all 0

theorem PeriodicMetricStatement_holds : SFLean.Full.Routes.PeriodicMetricStatement := by
  intro K _
  exact metricLaws_all K

end SFLean.Full.W.RTW019
