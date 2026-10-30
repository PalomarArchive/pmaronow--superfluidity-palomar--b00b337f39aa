module

public import SFLean.W.RTW080.Variation

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes
namespace SFLean.Full.W.RTW080

lemma area_isoperimetric (P : List Vertex) (hP : closed P) :
    |area P| ≤ (P.length : ℝ)^2 / 16 := by
  by_cases hne : P = []
  · simp [hne, area, edges]
  let x : Vertex → ℝ := fun a => intCoord a 0
  let y : Vertex → ℝ := fun a => intCoord a 1
  let vx := cyclicVariation x P
  let vy := cyclicVariation y P
  have hvx : 0 ≤ vx := cyclicVariation_nonneg x P
  have hvy : 0 ≤ vy := cyclicVariation_nonneg y P
  have hbudget : vx+vy ≤ (P.length : ℝ) := coordinate_variation_budget P hP
  obtain ⟨m,hm⟩ := cyclicVariation_center x P hne
  have hshift : area P = ((edges P).map fun e => (x e.1 - m) * (y e.2 - y e.1)).sum := by
    have h := centered_sum (edges P) x y m
    rw [cyclic_delta_sum y P] at h
    simpa only [mul_zero, add_zero, x, y, area] using h
  have harea : |area P| ≤ vx * vy / 4 := by
    calc
      |area P| = |((edges P).map fun e => (x e.1-m) * (y e.2-y e.1)).sum| := by rw [hshift]
      _ ≤ ((edges P).map fun e => |(x e.1-m) * (y e.2-y e.1)|).sum := abs_sum_map_le _ _
      _ ≤ ((edges P).map fun e => (vx/4) * |y e.2-y e.1|).sum := by
        apply List.sum_le_sum
        intro e he
        have hp : e.1 ∈ P := (List.of_mem_zip (by simpa only [edges] using he)).1
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hm e.1 hp) (abs_nonneg _)
      _ = vx * vy / 4 := by
        rw [List.sum_map_mul_left]
        change vx / 4 * vy = vx * vy / 4
        ring
  have hsquare : (vx+vy)^2 ≤ (P.length : ℝ)^2 := by
    have hprod := mul_nonneg (sub_nonneg.mpr hbudget)
      (show 0 ≤ (P.length : ℝ)+vx+vy by positivity)
    nlinarith
  nlinarith [sq_nonneg (vx-vy)]

end SFLean.Full.W.RTW080
