module

public import SFLean.W.CCAL64.Counts

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.CCAL64
open SFLean.Full.Contrib.CCAL SFLean.Full.Thermal.Energy

theorem scalar_mass {g : Geometry} {j : ℕ} (u : Scalar g j) :
    (∫ X, ‖u X‖ ^ 2 ∂configLaw g j) = ‖u‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner u u)]
  simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]

theorem denseCount_le {j : ℕ} (U : Set Point) (l : ℝ) (X : Config j) :
    denseCount U l X ≤ j := by
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_univ.trans (Fintype.card_fin j))

theorem integrable_denseCount_pow {g : Geometry} {j : ℕ} (U : Set Point)
    (l : ℝ) (u : Jet g j) (k : ℕ) :
    Integrable (fun X => (denseCount U l X : ℝ) ^ k * ‖u.1 X‖ ^ 2) (configLaw g j) := by
  apply ((Lp.memLp u.1).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).bdd_mul
    (c := (j : ℝ) ^ k) ((measurable_denseCount U l j).pow_const k).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun X => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _)
    (by exact_mod_cast denseCount_le U l X) k

theorem dense_jensen {g : Geometry} {j : ℕ} (U : Set Point) (l : ℝ)
    (u : Jet g j) (hn : ‖u.1‖ = 1) :
    (vectorExpect u (fun X => (denseCount U l X : ℝ))) ^ 2 ≤
      vectorExpect u (fun X => (denseCount U l X : ℝ) ^ 2) := by
  let m := vectorExpect u (fun X => (denseCount U l X : ℝ))
  have h1 : Integrable (fun X => (denseCount U l X : ℝ) * ‖u.1 X‖ ^ 2)
      (configLaw g j) := by simpa only [pow_one] using integrable_denseCount_pow U l u 1
  have h2 := integrable_denseCount_pow U l u 2
  have hw := (Lp.memLp u.1).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hvar : (fun X => ((denseCount U l X : ℝ) - m) ^ 2 * ‖u.1 X‖ ^ 2) =
      fun X => ((denseCount U l X : ℝ) ^ 2 * ‖u.1 X‖ ^ 2 -
        (2 * m) * ((denseCount U l X : ℝ) * ‖u.1 X‖ ^ 2)) + m ^ 2 * ‖u.1 X‖ ^ 2 := by
    funext X
    ring
  have hv : 0 ≤ ∫ X, ((denseCount U l X : ℝ) - m) ^ 2 * ‖u.1 X‖ ^ 2
      ∂configLaw g j := integral_nonneg fun X => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [hvar] at hv
  have hs : Integrable (fun X => (denseCount U l X : ℝ) ^ 2 * ‖u.1 X‖ ^ 2 -
      (2 * m) * ((denseCount U l X : ℝ) * ‖u.1 X‖ ^ 2)) (configLaw g j) :=
    h2.sub (h1.const_mul (2 * m))
  rw [integral_add hs (hw.const_mul (m ^ 2)),
    integral_sub h2 (h1.const_mul (2 * m)), integral_const_mul, integral_const_mul,
    scalar_mass, hn, one_pow, mul_one] at hv
  change 0 ≤ vectorExpect u (fun X => (denseCount U l X : ℝ) ^ 2) - (2 * m) * m + m ^ 2 at hv
  change m ^ 2 ≤ _
  nlinarith

theorem dense_expect_pairs {g : Geometry} {j : ℕ} (U : Set Point) (l V : ℝ)
    (hl : 0 < l) (hV : 0 < V) (hs : (denseCells U l).Finite)
    (hcard : ((denseCells U l).ncard : ℝ) ≤ 2 * V / l ^ 3)
    (u : Jet g j) (hn : ‖u.1‖ = 1)
    (hP : Integrable (fun X => gridPairs l Finset.univ X * ‖u.1 X‖ ^ 2) (configLaw g j)) :
    l ^ 3 / (2 * V) * (vectorExpect u (fun X => (denseCount U l X : ℝ))) ^ 2 -
      vectorExpect u (fun X => (denseCount U l X : ℝ)) ≤ vectorExpect u (gridPairs l Finset.univ) := by
  have h1 : Integrable (fun X => (denseCount U l X : ℝ) * ‖u.1 X‖ ^ 2)
      (configLaw g j) := by simpa only [pow_one] using integrable_denseCount_pow U l u 1
  have h2 := integrable_denseCount_pow U l u 2
  have hraw := integral_mono ((h2.const_mul (l ^ 3 / (2 * V))).sub h1) hP
    (by
      intro X
      have hh := mul_le_mul_of_nonneg_right
        (dense_pairs_bound U l V hl hV hs hcard X) (sq_nonneg ‖u.1 X‖)
      dsimp only [Pi.sub_apply]
      nlinarith [hh])
  rw [integral_sub' (h2.const_mul (l ^ 3 / (2 * V))) h1, integral_const_mul] at hraw
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_left (dense_jensen U l u hn)
    (by positivity : 0 ≤ l ^ 3 / (2 * V))) _).trans hraw

end SFLean.Full.W.CCAL64
