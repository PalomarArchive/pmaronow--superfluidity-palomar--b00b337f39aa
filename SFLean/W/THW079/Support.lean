module

public import SFLean.Full.Thermal.Spatial.QuantumLeaves

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace SFLean.Full.W.THW079

open Thermal.Energy Thermal.Spatial

theorem coordinateDistance_comm (g : Geometry) (x y : Point) (c : Fin 3) :
    coordinateDistance g x y c = coordinateDistance g y x c := by
  cases g <;> simp [coordinateDistance, dist_comm, abs_sub_comm]

theorem coordinateDistance_triangle (g : Geometry) (x y z : Point) (c : Fin 3) :
    coordinateDistance g x z c ≤ coordinateDistance g x y c + coordinateDistance g y z c := by
  cases g with
  | torus L => exact dist_triangle _ _ _
  | container U => exact abs_sub_le (x c) (y c) (z c)

theorem distance_eq_sqrt_coordinateDistance (g : Geometry) (x y : Point) :
    distance g x y = Real.sqrt (∑ c, coordinateDistance g x y c ^ 2) := by
  cases g <;> simp [distance, coordinateDistance, OAI.HardSphere.torusDistance, sq_abs]

theorem coordinateDistance_le_distance (g : Geometry) (x y : Point) (c : Fin 3) :
    coordinateDistance g x y c ≤ distance g x y := by
  rw [distance_eq_sqrt_coordinateDistance]
  apply Real.le_sqrt_of_sq_le
  exact Finset.single_le_sum (fun i _ => sq_nonneg (coordinateDistance g x y i)) (Finset.mem_univ c)

theorem distance_comm (g : Geometry) (x y : Point) : distance g x y = distance g y x := by
  rw [distance_eq_sqrt_coordinateDistance, distance_eq_sqrt_coordinateDistance]
  congr 1
  exact Finset.sum_congr rfl fun c _ => congrArg (fun t : ℝ => t ^ 2)
    (coordinateDistance_comm g x y c)

theorem centralRegion_separation (g : Geometry) (A : Finset Site) (a b : ℝ)
    (x y : Point) (hx : x ∈ centralRegion g A a) (hy : y ∉ centralRegion g A b) :
    b-a < distance g x y := by
  obtain ⟨v, hv, hxv⟩ := hx
  have houtside : ¬ ∀ c, coordinateDistance g y (sitePoint v) c < b := by
    intro h
    exact hy ⟨v, hv, h⟩
  push Not at houtside
  obtain ⟨c, hc⟩ := houtside
  have ht := coordinateDistance_triangle g y x (sitePoint v) c
  rw [coordinateDistance_comm g y x c] at ht
  have hd := coordinateDistance_le_distance g x y c
  linarith [hxv c]

theorem centralRegion_radius_separation (g : Geometry) (A : Finset Site) (r : ℝ)
    (x y : Point) (hx : x ∈ centralRegion g A (1/8))
    (hy : y ∉ centralRegion g A (1/4)) (hr : r < 1/8) : r < distance g x y := by
  have hsep := centralRegion_separation g A (1/8) (1/4) x y hx hy
  linarith

theorem allowed_join_of_separation (g : Geometry) (A : Finset Site) (r : ℝ)
    (n k : ℕ) (X : Config n) (Y : Config k)
    (hX : X ∈ allowed g r n univ) (hY : Y ∈ allowed g r k univ)
    (houtside : ∀ i, X i ∉ centralRegion g A (1/4))
    (hinside : ∀ i, Y i ∈ centralRegion g A (1/8)) (hr : r < 1/8) :
    (Fin.addCases X Y : Config (n+k)) ∈ allowed g r (n+k) univ := by
  constructor
  · intro i
    induction i using Fin.addCases with
    | left i => simpa using hX.1 i
    | right i => simpa using hY.1 i
  · intro i j hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simpa only [Fin.addCases_left] using
          hX.2 i j (by intro h; subst j; exact hij rfl)
      | right j =>
        simpa only [Fin.addCases_left, Fin.addCases_right, distance_comm g (X i) (Y j)] using
          centralRegion_radius_separation g A r (Y j) (X i) (hinside j) (houtside i) hr
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        simpa only [Fin.addCases_left, Fin.addCases_right] using
          centralRegion_radius_separation g A r (Y i) (X j) (hinside i) (houtside j) hr
      | right j =>
        simpa only [Fin.addCases_right] using
          hY.2 i j (by intro h; subst j; exact hij rfl)

end SFLean.Full.W.THW079
