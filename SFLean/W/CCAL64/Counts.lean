module

public import SFLean.Full.Contrib.CCAL.Global
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.CCAL64
open SFLean.Full.Contrib.CCAL SFLean.Full.Thermal.Energy

theorem gridCount_zero {j : ℕ} (l : ℝ) (I : Finset (Fin j))
    (X : Config j) (v : Site) (hv : v ∉ I.image (fun i => gridIndex l (X i))) :
    gridCount l I v X = 0 := by
  simp only [gridCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi hvi
  exact hv (Finset.mem_image.mpr ⟨i, hi, hvi⟩)

theorem gridPair_nonneg {j : ℕ} (l : ℝ) (I : Finset (Fin j))
    (X : Config j) (v : Site) :
    0 ≤ (gridCount l I v X : ℝ) * ((gridCount l I v X : ℝ) - 1) := by
  by_cases hn : gridCount l I v X = 0
  · simp [hn]
  · have h : (1 : ℝ) ≤ gridCount l I v X := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h)

theorem gridPair_summable {j : ℕ} (l : ℝ) (I : Finset (Fin j)) (X : Config j) :
    Summable (fun v : Site =>
      (gridCount l I v X : ℝ) * ((gridCount l I v X : ℝ) - 1)) := by
  apply summable_of_ne_finset_zero (s := I.image (fun i => gridIndex l (X i)))
  intro v hv
  simp [gridCount_zero l I X v hv]

theorem denseCount_sum {j : ℕ} (U : Set Point) (l : ℝ)
    (hs : (denseCells U l).Finite) (X : Config j) :
    (∑ v ∈ hs.toFinset, (gridCount l Finset.univ v X : ℝ)) = denseCount U l X := by
  exact_mod_cast (show (∑ v ∈ hs.toFinset, gridCount l Finset.univ v X) =
    denseCount U l X by
      simpa only [gridCount, denseCount, hs.mem_toFinset] using
        Finset.sum_card_fiberwise_eq_card_filter Finset.univ hs.toFinset
          (fun i => gridIndex l (X i)))

theorem dense_pairs_bound {j : ℕ} (U : Set Point) (l V : ℝ)
    (hl : 0 < l) (hV : 0 < V) (hs : (denseCells U l).Finite)
    (hcard : ((denseCells U l).ncard : ℝ) ≤ 2 * V / l ^ 3) (X : Config j) :
    l ^ 3 / (2 * V) * (denseCount U l X : ℝ) ^ 2 - denseCount U l X ≤
      gridPairs l Finset.univ X := by
  have hcount : (hs.toFinset.card : ℝ) ≤ 2 * V / l ^ 3 := by
    simpa only [Set.ncard_eq_toFinset_card _ hs] using hcard
  have hcs := sq_sum_le_card_mul_sum_sq (s := hs.toFinset)
    (f := fun v => (gridCount l Finset.univ v X : ℝ))
  rw [denseCount_sum U l hs X] at hcs
  have hpairs : (∑ v ∈ hs.toFinset,
      (gridCount l Finset.univ v X : ℝ) * ((gridCount l Finset.univ v X : ℝ) - 1)) ≤
      gridPairs l Finset.univ X := by
    exact (gridPair_summable l Finset.univ X).sum_le_tsum hs.toFinset
      (fun v _ => gridPair_nonneg l Finset.univ X v)
  have hsum : (∑ v ∈ hs.toFinset, (gridCount l Finset.univ v X : ℝ) ^ 2) ≤
      gridPairs l Finset.univ X + denseCount U l X := by
    calc
      _ = (∑ v ∈ hs.toFinset,
          (gridCount l Finset.univ v X : ℝ) * ((gridCount l Finset.univ v X : ℝ) - 1)) +
          denseCount U l X := by
        rw [← denseCount_sum U l hs X, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro v _
        ring
      _ ≤ _ := by linarith [hpairs]
  have hbound : (denseCount U l X : ℝ) ^ 2 ≤
      (2 * V / l ^ 3) * (gridPairs l Finset.univ X + denseCount U l X) :=
    hcs.trans ((mul_le_mul_of_nonneg_right hcount
      (Finset.sum_nonneg fun v _ => sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hsum (by positivity)))
  have hl3 : 0 < l ^ 3 := pow_pos hl _
  have hscaled : l ^ 3 * (denseCount U l X : ℝ) ^ 2 ≤
      2 * V * (gridPairs l Finset.univ X + denseCount U l X) := by
    have hh := (le_div_iff₀ hl3).mp
      (show (denseCount U l X : ℝ) ^ 2 ≤
        2 * V * (gridPairs l Finset.univ X + denseCount U l X) / l ^ 3 by
          simpa only [div_mul_eq_mul_div] using hbound)
    nlinarith
  apply (sub_le_iff_le_add).mpr
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ (by positivity : 0 < 2 * V)).mpr (by nlinarith [hscaled])

theorem measurable_gridIndex (l : ℝ) : Measurable (gridIndex l) :=
  Measurable.of_eval fun c =>
    ((measurable_pi_apply c : Measurable (fun x : Point => x c)).div_const l).floor

theorem measurable_denseCount (U : Set Point) (l : ℝ) (j : ℕ) :
    Measurable (fun X : Config j => (denseCount U l X : ℝ)) := by
  have heq : (fun X : Config j => (denseCount U l X : ℝ)) =
      fun X => ∑ i : Fin j, if gridIndex l (X i) ∈ denseCells U l then (1 : ℝ) else 0 := by
    funext X
    exact (Finset.sum_boole _ _).symm
  rw [heq]
  apply Finset.measurable_sum
  intro i _
  apply Measurable.ite _ measurable_const measurable_const
  exact (Set.to_countable (denseCells U l)).measurableSet.preimage
    ((measurable_gridIndex l).comp (measurable_pi_apply i))

end SFLean.Full.W.CCAL64
