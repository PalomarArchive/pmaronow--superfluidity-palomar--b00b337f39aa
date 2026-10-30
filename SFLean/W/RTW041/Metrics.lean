module

public import SFLean.Full.Routes.GeometryNodes

@[expose] public section

namespace SFLean.Full.W.RTW041

open SFLean.Full.Routes

theorem coordDist_self {K : ℕ} (x : Cell K) (i : Fin 3) :
    coordDist x x i = 0 := by
  cases K <;> simp [coordDist]

theorem coordDist_symm {K : ℕ} (x y : Cell K) (i : Fin 3) :
    coordDist x y i = coordDist y x i := by
  cases K with
  | zero =>
    change (x.coord i - y.coord i : ℤ).natAbs = (y.coord i - x.coord i : ℤ).natAbs
    omega
  | succ k => simp only [coordDist, Nat.dist_comm]

theorem coordDist_eq_zero {K : ℕ} (x y : Cell K) (i : Fin 3) :
    coordDist x y i = 0 ↔ x.coord i = y.coord i := by
  cases K with
  | zero =>
    change (x.coord i - y.coord i : ℤ).natAbs = 0 ↔ x.coord i = y.coord i
    exact Int.natAbs_eq_zero.trans sub_eq_zero
  | succ k =>
    have hx := ZMod.val_lt (x.coord i)
    have hy := ZMod.val_lt (y.coord i)
    have he : (x.coord i).val = (y.coord i).val ↔ x.coord i = y.coord i :=
      ⟨fun h => ZMod.val_injective (k + 1) h, congrArg ZMod.val⟩
    simp only [coordDist, Nat.dist]
    constructor
    · intro h
      apply he.mp
      have hd : Nat.dist (x.coord i).val (y.coord i).val < k + 1 := by
        unfold Nat.dist
        omega
      simp only [Nat.dist] at hd
      omega
    · intro h
      rw [h]
      simp

theorem coordDist_triangle {K : ℕ} (x y z : Cell K) (i : Fin 3) :
    coordDist x z i ≤ coordDist x y i + coordDist y z i := by
  cases K with
  | zero =>
    have h : ∀ a b c : ℤ, (a - c).natAbs ≤ (a - b).natAbs + (b - c).natAbs := by
      intro a b c
      have he : a - b + (b - c) = a - c := by omega
      simpa only [he] using Int.natAbs_add_le (a - b) (b - c)
    exact h (x.coord i) (y.coord i) (z.coord i)
  | succ k =>
    have hx := ZMod.val_lt (x.coord i)
    have hy := ZMod.val_lt (y.coord i)
    have hz := ZMod.val_lt (z.coord i)
    simp only [coordDist, Nat.dist]
    omega

theorem coordDist_le_dist {K : ℕ} (x y : Cell K) (i : Fin 3) :
    coordDist x y i ≤ dist x y :=
  Finset.le_sup (Finset.mem_univ i)

theorem dist_self {K : ℕ} (x : Cell K) : dist x x = 0 := by
  simp [SFLean.Full.Routes.dist, coordDist_self]

theorem dist_symm {K : ℕ} (x y : Cell K) : dist x y = dist y x := by
  unfold SFLean.Full.Routes.dist
  congr 1
  funext i
  exact coordDist_symm x y i

theorem dist_triangle {K : ℕ} (x y z : Cell K) :
    dist x z ≤ dist x y + dist y z := by
  apply Finset.sup_le
  intro i _
  exact (coordDist_triangle x y z i).trans
    (Nat.add_le_add (coordDist_le_dist x y i) (coordDist_le_dist y z i))

theorem dist_eq_zero {K : ℕ} (x y : Cell K) : dist x y = 0 ↔ x = y := by
  constructor
  · intro h
    have he : x.coord = y.coord := by
      funext i
      exact (coordDist_eq_zero x y i).mp (by have := coordDist_le_dist x y i; omega)
    cases x
    cases y
    cases he
    rfl
  · rintro rfl
    exact dist_self _

theorem face_dist {K : ℕ} (x y : Cell K) (h : face x y) :
    dist x y = 1 ∧ face y x := by
  obtain ⟨i, hi, hj⟩ := h
  constructor
  · apply Nat.le_antisymm
    · apply Finset.sup_le
      intro j _
      by_cases he : j = i
      · simp [he, hi]
      · rw [(coordDist_eq_zero x y j).mpr (hj j he)]
        exact Nat.zero_le _
    · have := coordDist_le_dist x y i
      omega
  · exact ⟨i, (coordDist_symm y x i).trans hi, fun j hji => (hj j hji).symm⟩

theorem metricLaws_holds (K : ℕ) : metricLaws K :=
  ⟨dist_self, dist_symm, dist_triangle, dist_eq_zero, face_dist⟩

theorem IntegerMetricStatement_holds : SFLean.Full.Routes.IntegerMetricStatement :=
  metricLaws_holds 0

theorem PeriodicMetricStatement_holds : SFLean.Full.Routes.PeriodicMetricStatement :=
  fun K _ => metricLaws_holds K

end SFLean.Full.W.RTW041
