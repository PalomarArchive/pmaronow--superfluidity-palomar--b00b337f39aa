module

public import SFLean.W.AMM14.SmallBall
public import SFLean.W.AMM14.GaussianComparison
public import SFLean.Full.Contrib.AMM14.Geometry
public import SFLean.W.F2SAN005.EventMeasurable
public import SFLean.W.LTX028.EndpointWindows

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.AMM14
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab

theorem integer_square_abs (k : ℤ) : |(k:ℝ)| ≤ (k:ℝ)^2 := by
  by_cases hk : k = 0
  · simp [hk]
  · have h : 1 ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hk
    nlinarith [sq_abs (k:ℝ)]

theorem centered_lift_minimal (L : Length) (hL : 100 ≤ L.val) (d : R3)
    (hd : ∀ c, |d c| ≤ L.val/2) (k : Fin 3 → ℤ) :
    ‖d‖ ≤ ‖d+L.val • integerVector k‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro c _
  have h := shifted_square_gap L.val (d c) hL (hd c) (k c)
  have hnonneg := mul_nonneg (sq_nonneg L.val)
    (sub_nonneg.mpr (integer_square_abs (k c)))
  change ‖d c‖^2 ≤ ‖d c+L.val*(k c:ℝ)‖^2
  simp only [Real.norm_eq_abs, sq_abs]
  linarith

theorem nearest_lift_exists (L : Length) (hL : 100 ≤ L.val) (y z : R3) :
    ∃ k₀ : Fin 3 → ℤ,
      (∀ c, |(z+L.val • integerVector k₀-y) c| ≤ L.val/2) ∧
      ∀ k : Fin 3 → ℤ,
        ‖z+L.val • integerVector k₀-y‖ ≤ ‖z+L.val • integerVector k-y‖ := by
  let k₀ : Fin 3 → ℤ := fun c => -⌊(z c-y c)/L.val+1/2⌋
  have hcoord : ∀ c, |(z+L.val • integerVector k₀-y) c| ≤ L.val/2 := by
    intro c
    have hlo := Int.floor_le ((z c-y c)/L.val+1/2)
    have hhi := Int.lt_floor_add_one ((z c-y c)/L.val+1/2)
    have hlo' := (mul_le_mul_of_nonneg_right hlo L.property.le)
    have hhi' := (mul_lt_mul_of_pos_right hhi L.property)
    rw [add_mul, div_mul_cancel₀ _ L.property.ne'] at hlo' hhi'
    change |z c+L.val*(k₀ c:ℝ)-y c| ≤ L.val/2
    dsimp [k₀]
    rw [Int.cast_neg, abs_le]
    constructor <;> linarith
  refine ⟨k₀, hcoord, ?_⟩
  intro k
  have he : z+L.val • integerVector k-y =
      (z+L.val • integerVector k₀-y)+L.val • integerVector (k-k₀) := by
    ext c
    simp [integerVector]
    ring
  rw [he]
  exact centered_lift_minimal L hL _ hcoord _

theorem distance_nonnegative (g : Geometry) (x y : R3) : 0 ≤ distance g x y := by
  cases g
  · exact Real.sqrt_nonneg _
  · exact norm_nonneg _

theorem distance_le_lift (g : Geometry) (x y : R3) : distance g x y ≤ ‖x-y‖ := by
  cases g
  · exact LTX028.torusDistance_project_le _ _ _
  · exact le_rfl

theorem distance_triangle (g : Geometry) (x y z : R3) :
    distance g x z ≤ distance g x y+distance g y z := by
  cases g
  · exact LTX028.torusDistance_triangle _ _ _ _
  · exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem distanceTo_le_site (g : Geometry) (A : Finset Site) (x : R3)
    (v : Site) (hv : v ∈ A) : distanceTo g A x ≤ distance g x (center v) := by
  apply csInf_le
  · exact ⟨0, fun _ ⟨_, _, he⟩ => he ▸ distance_nonnegative g x _⟩
  · exact ⟨v, hv, rfl⟩

theorem norm_segment_sub_le (y z : R3) (a : Time) :
    ‖segment y z a-y‖ ≤ ‖z-y‖ := by
  have he : segment y z a-y = a.val • (z-y) := by
    unfold segment
    module
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg a.property.1]
  exact mul_le_of_le_one_left (norm_nonneg _) a.property.2

theorem unitTube_neighborhood (g : Geometry) (A : Finset Site) (n : ℕ)
    (y z : R3) (v : Site) (hv : v ∈ A)
    (hy : distance g y (center v) ≤ 2*(n:ℝ)+16)
    (hz : ‖z-y‖ ≤ 2*(n:ℝ)+4) :
    unitTube y z ⊆ {w : ContainerPath 1 | ∀ a : Time, w a 0 ∈ neighborhood g A n} := by
  intro w hw a
  have hd := distance_triangle g (w a 0) y (center v)
  have hnorm := norm_sub_le_norm_sub_add_norm_sub (w a 0) (segment y z a) y
  have hseg := norm_segment_sub_le y z a
  have hdist := distance_le_lift g (w a 0) y
  have hsite := distanceTo_le_site g A (w a 0) v hv
  have hsmall := hw a
  change distanceTo g A (w a 0) < _
  linarith

end SFLean.Full.W.AMM14
