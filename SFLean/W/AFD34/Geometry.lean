module

public import SFLean.Full.Contrib.AFD.Localization
public import SFLean.W.F2TA001.Bridge
public import SFLean.W.THW071.ColorFactors

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD34
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.THW071

theorem distanceTo_triangle (g : Geometry) (A : Finset Site) (hA : A.Nonempty)
    (x y : Point) : distanceTo g A x ≤ distanceTo g A y + distance g x y := by
  have aux {E : Type} [MetricSpace E] (f : Point → E)
      (hf : ∀ x y, distance g x y = dist (f x) (f y)) :
      distanceTo g A x ≤ distanceTo g A y + distance g x y := by
    rw [SFLean.Full.W.F2TA001.distanceTo_infDist g f hf A hA,
      SFLean.Full.W.F2TA001.distanceTo_infDist g f hf A hA, hf]
    exact Metric.infDist_le_infDist_add_dist
  cases g with
  | torus L => exact aux _ (SFLean.Full.W.F2TA001.torusPoint_distance L)
  | container U => exact aux _ (SFLean.Full.W.F2TA001.container_distance U)

theorem distance_comm (g : Geometry) (x y : Point) : distance g x y = distance g y x := by
  cases g with
  | torus L =>
    simp only [SFLean.Full.W.F2TA001.torusPoint_distance, dist_comm]
  | container U =>
    simp only [SFLean.Full.W.F2TA001.container_distance, dist_comm]

theorem colorFactor_forces_inside {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} (S : Finset (Fin J)) (X : Config J)
    (hn : colorFactor m S X ≠ 0) (i : Fin J) (hi : m.inside (X i) = 1) : i ∈ S := by
  have ho : m.outside (X i) = 0 := by
    have he := hm.2.2.2.1 (X i)
    rw [hi] at he
    nlinarith [sq_nonneg (m.outside (X i))]
  by_contra hs
  have hh := (Finset.prod_ne_zero_iff.mp hn) i (Finset.mem_univ i)
  simp only [ite_eq_right hs, ho, ne_eq, not_true_eq_false] at hh

theorem localizedClose_le_selected {g : Geometry} {J : ℕ} (A : Finset Site)
    (hA : A.Nonempty) {h s : ℝ} (hh : 8 ≤ h) (hs : 2*s ≤ 1)
    {O : Set Point} {m : Masks} (hm : masksValid g O m)
    (hplateau : ∀ x, distanceTo g A x ≤ h → m.inside x = 1)
    (S : Finset (Fin J)) (X : Config J) (hn : colorFactor m S X ≠ 0) :
    localizedClose g A s X ≤ (nearCount g S s X : ℝ) := by
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro i hi
  obtain ⟨_, hd, k, hki, hik⟩ := Finset.mem_filter.mp hi
  have hiS : i ∈ S := colorFactor_forces_inside hm S X hn i
    (hplateau _ (by linarith))
  have hkS : k ∈ S := by
    apply colorFactor_forces_inside hm S X hn k
    apply hplateau
    have ht := distanceTo_triangle g A hA (X k) (X i)
    rw [distance_comm g (X k) (X i)] at ht
    linarith
  exact Finset.mem_filter.mpr ⟨hiS, k, hkS, hki, hik⟩

theorem localizedClose_le_color_sum {g : Geometry} {J : ℕ} (A : Finset Site)
    (hA : A.Nonempty) {h s : ℝ} (hh : 8 ≤ h) (hs : 2*s ≤ 1)
    {O : Set Point} {m : Masks} (hm : masksValid g O m)
    (hplateau : ∀ x, distanceTo g A x ≤ h → m.inside x = 1) (X : Config J) :
    localizedClose g A s X ≤
      ∑ S : Finset (Fin J), colorFactor m S X ^ 2 * (nearCount g S s X : ℝ) := by
  calc
    localizedClose g A s X =
        ∑ S : Finset (Fin J), colorFactor m S X ^ 2 * localizedClose g A s X := by
      rw [← Finset.sum_mul, colorFactor_partition hm, one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro S _
      by_cases hn : colorFactor m S X = 0
      · simp [hn]
      · exact mul_le_mul_of_nonneg_left
          (localizedClose_le_selected A hA hh hs hm hplateau S X hn) (sq_nonneg _)

end SFLean.Full.W.AFD34
