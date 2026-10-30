module

public import SFLean.Full.Contrib.AFD.Penalty
public import OAI.Analysis.HardSphere.PathBounds.LatticeExponentialSum
public import SFLean.W.THW045.Counts

@[expose] public section

noncomputable section
open Classical Set
open scoped BigOperators

namespace SFLean.Full.W.AFD39
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem distance_nonneg (g : Geometry) (x y : Point) : 0 ≤ distance g x y := by
  cases g <;> exact Real.sqrt_nonneg _

theorem distance_self (g : Geometry) (x : Point) : distance g x x = 0 := by
  cases g <;> simp [distance, OAI.HardSphere.torusDistance]

theorem distance_comm (g : Geometry) (x y : Point) : distance g x y = distance g y x := by
  cases g with
  | torus L => simp only [distance, OAI.HardSphere.torusDistance, dist_comm]
  | container U =>
    simp only [distance]
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    ring

theorem container_distance (U : Set Point) (x y : Point) :
    distance (.container U) x y = dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) := by
  simp [distance, dist_eq_norm, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]

theorem distance_triangle (g : Geometry) (x y z : Point) :
    distance g x z ≤ distance g x y + distance g y z := by
  cases g with
  | torus L => exact OAI.HardSphere.torusDistance_triangle' L _ _ _
  | container U =>
    simp only [container_distance]
    exact dist_triangle _ _ _

theorem distanceTo_attained (g : Geometry) (A : Finset Site) (hA : A.Nonempty)
    (x : Point) : ∃ v ∈ A, distanceTo g A x = distance g x (sitePoint v) := by
  obtain ⟨v, hv, hmin⟩ := A.exists_min_image (fun v => distance g x (sitePoint v)) hA
  refine ⟨v, hv, ?_⟩
  rw [distanceTo, ite_eq_right hA.ne_empty]
  apply le_antisymm
  · exact csInf_le ⟨0, by rintro d ⟨w, hw, rfl⟩; exact distance_nonneg g x _⟩
      ⟨v, hv, rfl⟩
  · refine le_csInf ?_ ?_
    · exact ⟨distance g x (sitePoint v), v, hv, rfl⟩
    · rintro d ⟨w, hw, rfl⟩
      exact hmin w hw

theorem distanceTo_le (g : Geometry) (A : Finset Site) {v : Site} (hv : v ∈ A)
    (x : Point) : distanceTo g A x ≤ distance g x (sitePoint v) := by
  rw [distanceTo, ite_eq_right (show A.Nonempty from ⟨v, hv⟩).ne_empty]
  exact csInf_le ⟨0, by rintro d ⟨w, hw, rfl⟩; exact distance_nonneg g x _⟩
    ⟨v, hv, rfl⟩

theorem distanceTo_triangle (g : Geometry) (A : Finset Site) (hA : A.Nonempty)
    (x y : Point) : distanceTo g A x ≤ distance g x y + distanceTo g A y := by
  obtain ⟨v, hv, he⟩ := distanceTo_attained g A hA y
  rw [he]
  exact (distanceTo_le g A hv x).trans (distance_triangle g x y (sitePoint v))

theorem rounded_coordinate (x : ℝ) : |x - (⌊x + 1/2⌋ : ℝ)| ≤ 1/2 := by
  rw [abs_le]
  constructor <;> linarith [Int.floor_le (x + 1/2), Int.lt_floor_add_one (x + 1/2)]

theorem circle_emod (K : ℕ) (n : ℤ) :
    (((n % (K : ℤ) : ℤ) : ℝ) : AddCircle (K : ℝ)) =
      ((n : ℝ) : AddCircle (K : ℝ)) := by
  rw [Int.emod_def]
  push_cast
  rw [mul_comm (K : ℝ), ← zsmul_eq_mul, AddCircle.coe_sub, AddCircle.coe_zsmul,
    AddCircle.coe_period, smul_zero, sub_zero]

theorem cellIndex_valid (g : Geometry) (hg : geometryValid g) (x : Point) :
    siteValid g (cellIndex g x) := by
  cases g with
  | container U => trivial
  | torus L =>
    obtain ⟨K, hK, hL⟩ := hg.1
    have hKz : 0 < (K : ℤ) := by omega
    intro c
    change 0 ≤ ⌊x c + 1/2⌋ % ⌊L.val⌋ ∧
      ((⌊x c + 1/2⌋ % ⌊L.val⌋ : ℤ) : ℝ) < L.val
    rw [hL, Int.floor_natCast]
    exact ⟨Int.emod_nonneg _ (ne_of_gt hKz), by
      exact_mod_cast Int.emod_lt_of_pos ⌊x c + 1/2⌋ hKz⟩

theorem cellIndex_distance (g : Geometry) (hg : geometryValid g) (x : Point) :
    distance g x (sitePoint (cellIndex g x)) ≤ 1 := by
  cases g with
  | container U =>
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, ?_⟩
    calc
      _ ≤ ∑ _c : Fin 3, (1/2 : ℝ)^2 := by
        apply Finset.sum_le_sum
        intro c _
        simpa only [sq_abs, sitePoint, cellIndex] using
          pow_le_pow_left₀ (abs_nonneg _) (rounded_coordinate (x c)) 2
      _ ≤ _ := by norm_num
  | torus L =>
    obtain ⟨K, hK, hL⟩ := hg.1
    have hc (c : Fin 3) :
        dist ((x c : ℝ) : AddCircle L.val)
          (((cellIndex (.torus L) x c : ℤ) : ℝ) : AddCircle L.val) ≤ 1/2 := by
      have he : (((cellIndex (.torus L) x c : ℤ) : ℝ) : AddCircle L.val) =
          (((⌊x c + 1/2⌋ : ℤ) : ℝ) : AddCircle L.val) := by
        change (((⌊x c + 1/2⌋ % ⌊L.val⌋ : ℤ) : ℝ) : AddCircle L.val) = _
        rw [hL, Int.floor_natCast]
        exact circle_emod K _
      rw [he, dist_eq_norm, ← QuotientAddGroup.mk_sub]
      exact QuotientAddGroup.norm_mk_le_norm.trans
        (by simpa only [Real.norm_eq_abs] using rounded_coordinate (x c))
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, ?_⟩
    calc
      _ ≤ ∑ _c : Fin 3, (1/2 : ℝ)^2 :=
        Finset.sum_le_sum fun c _ => pow_le_pow_left₀ dist_nonneg (hc c) 2
      _ ≤ _ := by norm_num

end SFLean.Full.W.AFD39
