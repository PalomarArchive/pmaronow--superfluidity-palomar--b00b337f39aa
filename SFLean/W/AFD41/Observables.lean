module

public import SFLean.Full.Contrib.AFD.Penalty
public import SFLean.W.THW045.Counts
public import SFLean.W.THW056.SpatialMeasurability
public import SFLean.W.THW023.StateLaw

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD41
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem distance_nonneg (g : Geometry) (x y : Point) : 0 ≤ distance g x y := by
  cases g <;> exact Real.sqrt_nonneg _

theorem distanceTo_nonneg (g : Geometry) (A : Finset Site) (x : Point) :
    0 ≤ distanceTo g A x := by
  unfold distanceTo
  split_ifs with hA
  · exact le_rfl
  · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hA
    refine le_csInf ?_ ?_
    · exact ⟨distance g x (sitePoint v), v, hv, rfl⟩
    · rintro d ⟨w, hw, rfl⟩
      exact distance_nonneg g x (sitePoint w)

theorem exp_distanceTo_le_one (g : Geometry) (A : Finset Site) (x : Point) :
    Real.exp (-distanceTo g A x) ≤ 1 := by
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (distanceTo_nonneg g A x))

theorem siteWeight_nonneg (g : Geometry) (A : Finset Site) (v : Site) :
    0 ≤ siteWeight g A v := by
  unfold siteWeight
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

theorem siteWeight_le_exp (g : Geometry) (A : Finset Site) (v : Site) :
    siteWeight g A v ≤ Real.exp (-distanceTo g A (sitePoint v)) := by
  unfold siteWeight
  split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

theorem cell_pair_nonneg (g : Geometry) {j : ℕ} (v : Site) (X : Config j) :
    0 ≤ (cellCount g Finset.univ v X : ℝ) * ((cellCount g Finset.univ v X : ℝ)-1) := by
  by_cases h : cellCount g Finset.univ v X = 0
  · simp [h]
  · have hn : (1 : ℝ) ≤ cellCount g Finset.univ v X := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hn)

theorem summable_cell_weight (g : Geometry) {j : ℕ} (X : Config j) (w : Site → ℝ) :
    Summable (fun v => w v * (cellCount g Finset.univ v X : ℝ)) := by
  apply summable_of_ne_finset_zero (s := Finset.univ.image (fun i => cellIndex g (X i)))
  intro v hv
  rw [THW045.cellCount_eq_zero_of_not_mem_image Finset.univ X v hv]
  simp

theorem summable_pair_weight (g : Geometry) {j : ℕ} (X : Config j) (w : Site → ℝ) :
    Summable (fun v => w v * (cellCount g Finset.univ v X : ℝ) *
      ((cellCount g Finset.univ v X : ℝ)-1)) := by
  apply summable_of_ne_finset_zero (s := Finset.univ.image (fun i => cellIndex g (X i)))
  intro v hv
  rw [THW045.cellCount_eq_zero_of_not_mem_image Finset.univ X v hv]
  simp

theorem weightedCount_bounds (g : Geometry) (A : Finset Site) {j : ℕ} (X : Config j) :
    0 ≤ weightedCount g A X ∧ weightedCount g A X ≤ (j : ℝ) := by
  unfold weightedCount
  split_ifs
  · exact ⟨le_rfl, by positivity⟩
  · refine ⟨Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le), ?_⟩
    calc
      _ ≤ ∑ _i : Fin j, (1 : ℝ) :=
        Finset.sum_le_sum (fun i _ => exp_distanceTo_le_one g A (X i))
      _ = _ := by simp

theorem weightedPairs_bounds (g : Geometry) (A : Finset Site) {j : ℕ} (X : Config j) :
    0 ≤ weightedPairs g A X ∧ weightedPairs g A X ≤ (j : ℝ)^2 := by
  have hs : Summable (fun v => (cellCount g Finset.univ v X : ℝ) *
      ((cellCount g Finset.univ v X : ℝ)-1)) := by
    simpa using summable_pair_weight g X (fun _ => 1)
  refine ⟨tsum_nonneg (fun v => ?_), ?_⟩
  · simpa only [mul_assoc] using
      mul_nonneg (Real.exp_pos _).le (cell_pair_nonneg g v X)
  · calc
      _ ≤ pairCount g Finset.univ X := by
        apply (summable_pair_weight g X _).tsum_le_tsum _ hs
        intro v
        simpa only [mul_assoc, one_mul] using
          mul_le_mul_of_nonneg_right (exp_distanceTo_le_one g A (sitePoint v))
            (cell_pair_nonneg g v X)
      _ ≤ _ := by simpa using THW045.pairCount_le_card_sq g Finset.univ X

theorem measurable_weightedPairs (g : Geometry) (A : Finset Site) {j : ℕ} :
    Measurable (weightedPairs (j := j) g A) := by
  apply Measurable.tsum
  intro v
  have hm : Measurable (fun X : Config j => (cellCount g Finset.univ v X : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      (THW056.measurable_cellCount g Finset.univ v)
  exact (measurable_const.mul hm).mul (hm.sub_const 1)

theorem integrable_weightedCount {g : Geometry} {j : ℕ} {r : ℝ} {O : Set Point}
    (σ : State g j) (hσ : stateValid r O σ) (A : Finset Site) :
    Integrable (weightedCount g A) (positionLaw σ) := by
  let := THW023.positionLaw_probability σ hσ
  apply (integrable_const (j : ℝ)).mono'
    (THW056.measurable_weightedCount g A).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun X => by
    rw [Real.norm_eq_abs, abs_of_nonneg (weightedCount_bounds g A X).1]
    exact (weightedCount_bounds g A X).2

theorem integrable_weightedPairs {g : Geometry} {j : ℕ} {r : ℝ} {O : Set Point}
    (σ : State g j) (hσ : stateValid r O σ) (A : Finset Site) :
    Integrable (weightedPairs g A) (positionLaw σ) := by
  let := THW023.positionLaw_probability σ hσ
  apply (integrable_const ((j : ℝ)^2)).mono'
    (measurable_weightedPairs g A).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun X => by
    rw [Real.norm_eq_abs, abs_of_nonneg (weightedPairs_bounds g A X).1]
    exact (weightedPairs_bounds g A X).2

end SFLean.Full.W.AFD41
