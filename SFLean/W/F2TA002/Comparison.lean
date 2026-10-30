module

public import SFLean.W.F2TA002.Geometry

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.F2TA002
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Fix2.THM1

theorem spatialCutoff_bounds (t : ℝ) : 0 ≤ spatialCutoff t ∧ spatialCutoff t ≤ 1 := by
  have h₀ : 0 ≤ max 0 (min 1 (6-t)) := le_max_left _ _
  have h₁ : max 0 (min 1 (6-t)) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  constructor
  · exact sq_nonneg _
  · unfold spatialCutoff
    nlinarith

theorem neighborCutoff_bounds (t : ℝ) : 0 ≤ neighborCutoff t ∧ neighborCutoff t ≤ 1 := by
  have h₀ : 0 ≤ max 0 (min 1 (2-t)) := le_max_left _ _
  have h₁ : max 0 (min 1 (2-t)) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  constructor
  · exact sq_nonneg _
  · unfold neighborCutoff
    nlinarith

theorem spatialCutoff_one (t : ℝ) (ht : t ≤ 5) : spatialCutoff t = 1 := by
  simp [spatialCutoff, min_eq_left (show 1 ≤ 6-t by linarith)]

theorem neighborCutoff_one (t : ℝ) (ht : t ≤ 1) : neighborCutoff t = 1 := by
  simp [neighborCutoff, min_eq_left (show 1 ≤ 2-t by linarith)]

theorem spatialCutoff_zero (t : ℝ) (ht : 6 ≤ t) : spatialCutoff t = 0 := by
  have hh : min 1 (6-t) ≤ 0 := (min_le_right _ _).trans (by linarith)
  simp [spatialCutoff, max_eq_left hh]

theorem neighborCutoff_zero (t : ℝ) (ht : 2 ≤ t) : neighborCutoff t = 0 := by
  have hh : min 1 (2-t) ≤ 0 := (min_le_right _ _).trans (by linarith)
  simp [neighborCutoff, max_eq_left hh]

theorem nearestFactor_bddAbove {j : ℕ} (g : Geometry) (s : ℝ) (X : Config j) (i : Fin j) :
    BddAbove (insert 0 (Set.range (fun k : {k : Fin j // k ≠ i} =>
      neighborCutoff (distance g (X i) (X k.val) / s)))) := by
  refine ⟨1, ?_⟩
  rintro z (rfl | ⟨k, rfl⟩)
  · norm_num
  · exact (neighborCutoff_bounds _).2

theorem nearestFactor_bounds {j : ℕ} (g : Geometry) (s : ℝ) (X : Config j) (i : Fin j) :
    0 ≤ nearestFactor g s X i ∧ nearestFactor g s X i ≤ 1 := by
  constructor
  · exact le_csSup (nearestFactor_bddAbove g s X i) (Set.mem_insert _ _)
  · apply csSup_le (Set.insert_nonempty _ _)
    rintro z (rfl | ⟨k, rfl⟩)
    · norm_num
    · exact (neighborCutoff_bounds _).2

theorem nearestFactor_one {j : ℕ} (g : Geometry) (s : ℝ) (hs : 0 < s)
    (X : Config j) (i : Fin j) (h : ∃ k, k ≠ i ∧ distance g (X i) (X k) ≤ s) :
    nearestFactor g s X i = 1 := by
  obtain ⟨k, hki, hk⟩ := h
  apply le_antisymm (nearestFactor_bounds g s X i).2
  have hh := neighborCutoff_one (distance g (X i) (X k)/s) ((div_le_one hs).mpr hk)
  rw [← hh]
  apply le_csSup (nearestFactor_bddAbove g s X i)
  exact Set.mem_insert_of_mem _ ⟨⟨k, hki⟩, rfl⟩

theorem nearestFactor_zero {j : ℕ} (g : Geometry) (s : ℝ) (hs : 0 < s)
    (X : Config j) (i : Fin j)
    (h : ¬ ∃ k, k ≠ i ∧ distance g (X i) (X k) ≤ 2*s) :
    nearestFactor g s X i = 0 := by
  apply le_antisymm _ (nearestFactor_bounds g s X i).1
  apply csSup_le (Set.insert_nonempty _ _)
  rintro z (rfl | ⟨k, rfl⟩)
  · exact le_rfl
  · have hd : 2*s < distance g (X i) (X k.val) := by
      by_contra hn
      exact h ⟨k.val, k.property, le_of_not_gt hn⟩
    change neighborCutoff (distance g (X i) (X k.val) / s) ≤ 0
    rw [neighborCutoff_zero _ ((le_div_iff₀ hs).mpr hd.le)]

theorem distanceTo_le (g : Geometry) (A : Finset Site) (x : Point)
    (v : Site) (hv : v ∈ A) : distanceTo g A x ≤ distance g x (sitePoint v) := by
  have hA : A ≠ ∅ := Finset.ne_empty_of_mem hv
  have he : {d | ∃ w ∈ A, d = distance g x (sitePoint w)} =
      (fun w => distance g x (sitePoint w)) '' (A : Set Site) := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe]
    aesop
  unfold distanceTo
  rw [ite_eq_right hA, he]
  exact csInf_le (A.finite_toSet.image _).bddBelow (Set.mem_image_of_mem _ hv)

theorem closeEnlargement_basic {j : ℕ} (g : Geometry) (A : Finset Site) (s : ℝ)
    (hs : 0 < s) (X : Config j) :
    0 ≤ closeEnlargement g A s X ∧ closeEnlargement g A s X ≤ localizedClose g A s X := by
  have hterm (i : Fin j) :
      0 ≤ spatialCutoff (distanceTo g A (X i))*nearestFactor g s X i :=
    mul_nonneg (spatialCutoff_bounds _).1 (nearestFactor_bounds g s X i).1
  constructor
  · unfold closeEnlargement
    split_ifs
    · exact le_rfl
    · exact Finset.sum_nonneg (fun i _ => hterm i)
  · by_cases hA : A = ∅
    · simp only [closeEnlargement, hA, ite_true]
      unfold localizedClose
      positivity
    rw [closeEnlargement, ite_eq_right hA]
    simp only [localizedClose, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
    apply Finset.sum_le_sum
    intro i _
    split_ifs with hi
    · exact (mul_le_mul_of_nonneg_right (spatialCutoff_bounds _).2
        (nearestFactor_bounds g s X i).1).trans (by simpa using (nearestFactor_bounds g s X i).2)
    · by_cases hd : distanceTo g A (X i) ≤ 6
      · rw [nearestFactor_zero g s hs X i (fun hk => hi ⟨hd, hk⟩), mul_zero]
      · rw [spatialCutoff_zero _ (le_of_not_ge hd), zero_mul]

theorem closeCount_sum {j : ℕ} (g : Geometry) (A : Finset Site) (s : ℝ) (X : Config j) :
    (∑ v ∈ A, (closeCount g v s X : ℝ)) = ∑ i : Fin j,
      if ∃ k, k ≠ i ∧ distance g (X i) (X k) ≤ s then
        ((A.filter (fun v => distance g (X i) (sitePoint v) ≤ 5)).card : ℝ) else 0 := by
  simp only [closeCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with hi <;> simp [hi]

theorem closeCount_sum_le {j : ℕ} (g : Geometry) (hg : geometryValid g)
    (A : Finset Site) (hA : sitesValid g A) (s : ℝ) (hs : 0 < s) (X : Config j) :
    (∑ v ∈ A, (closeCount g v s X : ℝ)) ≤ (13^3 : ℝ)*closeEnlargement g A s X := by
  by_cases he : A = ∅
  · simp [he, closeEnlargement]
  rw [closeCount_sum, closeEnlargement, ite_eq_right he, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have ht : 0 ≤ (13^3 : ℝ) *
      (spatialCutoff (distanceTo g A (X i))*nearestFactor g s X i) :=
    mul_nonneg (by norm_num)
      (mul_nonneg (spatialCutoff_bounds _).1 (nearestFactor_bounds g s X i).1)
  split_ifs with hi
  · by_cases hv : (A.filter (fun v => distance g (X i) (sitePoint v) ≤ 5)).Nonempty
    · obtain ⟨v, hv⟩ := hv
      obtain ⟨hvA, hvd⟩ := Finset.mem_filter.mp hv
      rw [spatialCutoff_one _ ((distanceTo_le g A (X i) v hvA).trans hvd),
        nearestFactor_one g s hs X i hi, mul_one, mul_one]
      have hcard := near_sites_card_le g hg (X i)
        (A.filter (fun v => distance g (X i) (sitePoint v) ≤ 5))
        (fun v hv => hA v (Finset.mem_filter.mp hv).1)
        (fun v hv => (Finset.mem_filter.mp hv).2)
      exact_mod_cast hcard
    · rw [Finset.not_nonempty_iff_eq_empty.mp hv, Finset.card_empty, Nat.cast_zero]
      exact ht
  · exact ht

theorem CloseComparisonStatementV2_holds : CloseComparisonStatementV2 := by
  refine ⟨13^3, by norm_num, ?_⟩
  intro p b hp hs A hA X
  have hbasic := closeEnlargement_basic p.geometry A (scale p b) hs X
  exact ⟨hbasic.1, hbasic.2, closeCount_sum_le p.geometry hp.1 A hA (scale p b) hs X⟩

end SFLean.Full.W.F2TA002
