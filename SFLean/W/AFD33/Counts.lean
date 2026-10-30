module

public import SFLean.Full.Contrib.AFD33.PairMoment
public import SFLean.W.THW045.Counts
public import SFLean.W.THW063.StateSymmetry

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD33
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open Contrib.AFD33

def cellPairKernel (g : Geometry) (z : Point × Point) : ℝ :=
  if cellIndex g z.1 = cellIndex g z.2 then 1 else 0

def cellWeightPairs {J : ℕ} (g : Geometry) (c : Site → ℝ) (X : Config J) : ℝ :=
  ∑' v : Site, c v * (cellCount g Finset.univ v X : ℝ) *
    ((cellCount g Finset.univ v X : ℝ) - 1)

theorem cellWeightPairs_eq_sum_labels {J : ℕ} (g : Geometry) (c : Site → ℝ)
    (X : Config J) :
    cellWeightPairs g c X = ∑ i, c (cellIndex g (X i)) *
      ((cellCount g Finset.univ (cellIndex g (X i)) X : ℝ) - 1) := by
  let S := Finset.univ.image (fun i : Fin J => cellIndex g (X i))
  have ht : cellWeightPairs g c X = ∑ v ∈ S,
      c v * (cellCount g Finset.univ v X : ℝ) *
        ((cellCount g Finset.univ v X : ℝ) - 1) := by
    apply tsum_eq_sum
    intro v hv
    rw [THW045.cellCount_eq_zero_of_not_mem_image Finset.univ X v hv]
    simp
  rw [ht]
  calc
    _ = ∑ v ∈ S, ∑ i ∈ Finset.univ.filter (fun i => cellIndex g (X i) = v),
        c v * ((cellCount g Finset.univ v X : ℝ) - 1) := by
      apply Finset.sum_congr rfl
      intro v _
      simp only [Finset.sum_const, nsmul_eq_mul, cellCount]
      ring
    _ = ∑ v ∈ S, ∑ i ∈ Finset.univ.filter (fun i => cellIndex g (X i) = v),
        c (cellIndex g (X i)) *
          ((cellCount g Finset.univ (cellIndex g (X i)) X : ℝ) - 1) := by
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to
      (fun i hi => Finset.mem_image_of_mem _ hi) _

theorem cell_pairs_row {J : ℕ} (g : Geometry) (X : Config J) (i : Fin J) :
    (∑ k, if i ≠ k ∧ cellIndex g (X i) = cellIndex g (X k) then (1 : ℝ) else 0) =
      (cellCount g Finset.univ (cellIndex g (X i)) X : ℝ) - 1 := by
  have he :
      (∑ k, if i ≠ k ∧ cellIndex g (X i) = cellIndex g (X k) then (1 : ℝ) else 0) + 1 =
        ∑ k, if cellIndex g (X k) = cellIndex g (X i) then (1 : ℝ) else 0 := by
    calc
      _ = ∑ k, ((if i ≠ k ∧ cellIndex g (X i) = cellIndex g (X k) then (1 : ℝ) else 0) +
          (if k = i then 1 else 0)) := by simp [Finset.sum_add_distrib]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hik : i = k
        · subst k
          simp
        · by_cases hc : cellIndex g (X i) = cellIndex g (X k)
          · simp [hik, Ne.symm hik, hc]
          · simp [hik, Ne.symm hik, hc, Ne.symm hc]
  rw [← THW045.cellCount_eq_sum_ite] at he
  linarith

theorem cellWeightPairs_eq_orderedPairs {J : ℕ} (g : Geometry) (c : Site → ℝ)
    (X : Config J) :
    cellWeightPairs g c X = orderedPairs
      (fun z => c (cellIndex g z.1) * cellPairKernel g z) X := by
  rw [cellWeightPairs_eq_sum_labels]
  unfold orderedPairs
  apply Finset.sum_congr rfl
  intro i _
  rw [← cell_pairs_row, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold cellPairKernel
  split_ifs <;> simp_all

theorem pairCount_eq_orderedPairs {J : ℕ} (g : Geometry) (X : Config J) :
    pairCount g Finset.univ X = orderedPairs (cellPairKernel g) X := by
  simpa only [cellWeightPairs, pairCount, one_mul] using
    cellWeightPairs_eq_orderedPairs g (fun _ => 1) X

theorem measurable_cellPairKernel (g : Geometry) : Measurable (cellPairKernel g) := by
  apply Measurable.ite _ measurable_const measurable_const
  exact measurableSet_eq_fun ((THW045.measurable_cellIndex g).comp measurable_fst)
    ((THW045.measurable_cellIndex g).comp measurable_snd)

theorem cellPairKernel_bounds (g : Geometry) (z : Point × Point) :
    0 ≤ cellPairKernel g z ∧ cellPairKernel g z ≤ 1 := by
  unfold cellPairKernel
  split_ifs <;> norm_num

theorem measurable_orderedPairs {J : ℕ} {F : Point × Point → ℝ}
    (hF : Measurable F) : Measurable (orderedPairs (J := J) F) := by
  unfold orderedPairs
  apply Finset.measurable_sum
  intro i _
  apply Finset.measurable_sum
  intro k _
  split_ifs
  · exact hF.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply k))
  · exact measurable_const

theorem orderedPairs_bounds {J : ℕ} {F : Point × Point → ℝ}
    (hF : ∀ z, 0 ≤ F z ∧ F z ≤ 1) (X : Config J) :
    0 ≤ orderedPairs F X ∧ orderedPairs F X ≤ (J : ℝ)^2 := by
  constructor
  · apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro k _
    split_ifs
    · exact (hF _).1
    · rfl
  · calc
      _ ≤ ∑ _i : Fin J, ∑ _k : Fin J, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro k _
        split_ifs
        · exact (hF _).2
        · norm_num
      _ = _ := by simp [sq]

theorem integrable_orderedPairs {g : Geometry} {J : ℕ} {r : ℝ} {O : Set Point}
    {σ : State g J} (hσ : stateValid r O σ) {F : Point × Point → ℝ}
    (hF : Measurable F) (hb : ∀ z, 0 ≤ F z ∧ F z ≤ 1) :
    Integrable (orderedPairs F) (positionLaw σ) := by
  have := THW063.positionLaw_probability σ hσ
  apply (integrable_const ((J : ℝ)^2)).mono'
    (measurable_orderedPairs hF).aestronglyMeasurable
  apply ae_of_all
  intro X
  rw [Real.norm_eq_abs, abs_of_nonneg (orderedPairs_bounds hb X).1]
  exact (orderedPairs_bounds hb X).2

end SFLean.Full.W.AFD33
