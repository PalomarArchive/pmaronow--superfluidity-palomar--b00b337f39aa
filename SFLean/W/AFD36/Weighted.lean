module

public import SFLean.Full.Contrib.AFD.Penalty
public import SFLean.W.THW045.Counts
public import SFLean.W.THW056.SpatialMeasurability
public import SFLean.W.THW023.StateLaw

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD36
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem distance_nonneg (g : Geometry) (x y : Point) : 0 ≤ distance g x y := by
  cases g <;> exact Real.sqrt_nonneg _

theorem distanceTo_nonneg (g : Geometry) (A : Finset Site) (x : Point) :
    0 ≤ distanceTo g A x := by
  unfold distanceTo
  split_ifs with hA
  · exact le_rfl
  · apply le_csInf
    · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hA
      exact ⟨distance g x (sitePoint v), v, hv, rfl⟩
    · rintro d ⟨v, hv, rfl⟩
      exact distance_nonneg g x _

theorem distanceTo_le (g : Geometry) (A : Finset Site) (x : Point)
    {v : Site} (hv : v ∈ A) : distanceTo g A x ≤ distance g x (sitePoint v) := by
  rw [distanceTo, ite_eq_right (Finset.ne_empty_of_mem hv)]
  exact csInf_le ⟨0, by rintro d ⟨w, hw, rfl⟩; exact distance_nonneg g x _⟩
    ⟨v, hv, rfl⟩

theorem spatialWeight_bounds (g : Geometry) (A : Finset Site) (x : Point) :
    0 ≤ Real.exp (-distanceTo g A x) ∧ Real.exp (-distanceTo g A x) ≤ 1 := by
  exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (distanceTo_nonneg g A x))⟩

theorem weightedCount_bounds {j : ℕ} (g : Geometry) (A : Finset Site) (X : Config j) :
    0 ≤ weightedCount g A X ∧ weightedCount g A X ≤ j := by
  unfold weightedCount
  split_ifs
  · exact ⟨le_rfl, Nat.cast_nonneg _⟩
  · refine ⟨Finset.sum_nonneg (fun i _ => (spatialWeight_bounds g A (X i)).1), ?_⟩
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => (spatialWeight_bounds g A (X i)).2)

theorem cellTotal_bounds {j : ℕ} (g : Geometry) (A : Finset Site) (X : Config j) :
    0 ≤ cellTotal g A X ∧ cellTotal g A X ≤ (A.card : ℝ) * j := by
  refine ⟨Finset.sum_nonneg (fun v _ => Nat.cast_nonneg _), ?_⟩
  calc
    cellTotal g A X ≤ ∑ _v ∈ A, (j : ℝ) := by
      apply Finset.sum_le_sum
      intro v hv
      exact_mod_cast (by simpa using THW045.cellCount_le_card g Finset.univ v X :
        cellCount g Finset.univ v X ≤ j)
    _ = _ := by simp

theorem weightedPairs_eq_labels {j : ℕ} (g : Geometry) (A : Finset Site) (X : Config j) :
    weightedPairs g A X = ∑ i : Fin j,
      Real.exp (-distanceTo g A (sitePoint (cellIndex g (X i)))) *
        ((cellCount g Finset.univ (cellIndex g (X i)) X : ℝ) - 1) := by
  rw [weightedPairs, tsum_eq_sum (s := Finset.univ.image (fun i : Fin j => cellIndex g (X i)))
    (fun v hv => by rw [THW045.cellCount_eq_zero_of_not_mem_image Finset.univ X v hv]; simp)]
  calc
    _ = ∑ v ∈ Finset.univ.image (fun i : Fin j => cellIndex g (X i)),
        ∑ i ∈ Finset.univ.filter (fun i => cellIndex g (X i) = v),
          Real.exp (-distanceTo g A (sitePoint v)) *
            ((cellCount g Finset.univ v X : ℝ) - 1) := by
      simp only [Finset.sum_const, nsmul_eq_mul, cellCount]
      apply Finset.sum_congr rfl
      intro v hv
      ring
    _ = ∑ v ∈ Finset.univ.image (fun i : Fin j => cellIndex g (X i)),
        ∑ i ∈ Finset.univ.filter (fun i => cellIndex g (X i) = v),
          Real.exp (-distanceTo g A (sitePoint (cellIndex g (X i)))) *
            ((cellCount g Finset.univ (cellIndex g (X i)) X : ℝ) - 1) := by
      apply Finset.sum_congr rfl
      intro v hv
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to
      (fun i hi => Finset.mem_image_of_mem _ hi) _

theorem measurable_weightedPairs {j : ℕ} (g : Geometry) (A : Finset Site) :
    Measurable (weightedPairs (j := j) g A) := by
  simp_rw [show weightedPairs (j := j) g A = fun X => ∑ i : Fin j,
      Real.exp (-distanceTo g A (sitePoint (cellIndex g (X i)))) *
        ((cellCount g Finset.univ (cellIndex g (X i)) X : ℝ) - 1) from
      funext (weightedPairs_eq_labels g A)]
  apply Finset.measurable_sum
  intro i hi
  apply Measurable.mul
  · exact (measurable_of_countable (fun v : Site =>
        Real.exp (-distanceTo g A (sitePoint v)))).comp
      ((THW056.measurable_cellIndex g).comp (measurable_pi_apply i))
  · simp_rw [THW045.cellCount_eq_sum_ite]
    apply Measurable.sub_const
    apply Finset.measurable_sum
    intro k hk
    apply Measurable.ite _ measurable_const measurable_const
    exact measurableSet_eq_fun
      ((THW056.measurable_cellIndex g).comp (measurable_pi_apply k))
      ((THW056.measurable_cellIndex g).comp (measurable_pi_apply i))

theorem weightedPairs_bounds {j : ℕ} (g : Geometry) (A : Finset Site) (X : Config j) :
    0 ≤ weightedPairs g A X ∧ weightedPairs g A X ≤ (j : ℝ)^2 := by
  rw [weightedPairs_eq_labels]
  have hn (i : Fin j) : 0 ≤ (cellCount g Finset.univ (cellIndex g (X i)) X : ℝ) - 1 := by
    have h := THW045.cellCount_pos_of_mem g Finset.univ X (Finset.mem_univ i)
    exact sub_nonneg.mpr (by exact_mod_cast h)
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (Real.exp_pos _).le (hn i)), ?_⟩
  calc
    _ ≤ ∑ _i : Fin j, (j : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      calc
        _ ≤ 1 * ((cellCount g Finset.univ (cellIndex g (X i)) X : ℝ) - 1) :=
          mul_le_mul_of_nonneg_right (spatialWeight_bounds g A _).2 (hn i)
        _ ≤ j := by
          have h : (cellCount g Finset.univ (cellIndex g (X i)) X : ℝ) ≤ j := by
            exact_mod_cast (by simpa using
              THW045.cellCount_le_card g Finset.univ (cellIndex g (X i)) X :
                cellCount g Finset.univ (cellIndex g (X i)) X ≤ j)
          linarith
    _ = _ := by simp [sq]

theorem integrable_of_bounded {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {M : ℝ}
    (h : ∀ x, 0 ≤ f x ∧ f x ≤ M) : Integrable f μ := by
  exact (integrable_const M).mono' hf.aestronglyMeasurable
    (ae_of_all _ (fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (h x).1]; exact (h x).2))

end SFLean.Full.W.AFD36
