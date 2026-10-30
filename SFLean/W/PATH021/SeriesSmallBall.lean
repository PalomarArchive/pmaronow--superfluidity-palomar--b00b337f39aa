module

public import SFLean.Full.Defs.Paths.SupportNodes
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.PATH021

open SFLean.Full.Defs.Paths

theorem noise_probability : IsProbabilityMeasure noiseLaw := by
  unfold noiseLaw
  infer_instance

theorem bridge_eq_series (hseries : GaussianSeriesStatement) (ω : Noise) :
    bridge ω = ∑' n, level n ω := by
  unfold bridge
  rw [(hseries.2.2 ω).2]
  unfold wienerPath
  abel

theorem ae_bridge_eq_head_add_tail (hseries : GaussianSeriesStatement) (m : ℕ) :
    ∀ᵐ ω ∂noiseLaw, bridge ω = seriesHead m ω + seriesTail m ω := by
  filter_upwards [hseries.2.1] with ω hω
  rw [bridge_eq_series hseries]
  exact (hω.sum_add_tsum_nat_add m).symm

theorem scalar_bridge_small_ball (hseries : GaussianSeriesStatement)
    (htail : SeriesTailControlStatement) (hhead : SeriesHeadSmallStatement)
    (hindep : SeriesHeadTailIndependentStatement) (ε : ℝ) (hε : 0 < ε) :
    0 < noiseLaw {ω | ‖bridge ω‖ < ε} := by
  obtain ⟨m, hm⟩ := htail hseries (ε / 2) (half_pos hε)
  have htailpos : 0 < noiseLaw {ω | ‖seriesTail m ω‖ < ε / 2} :=
    lt_of_lt_of_le (by norm_num) hm
  have hi : noiseLaw
      ({ω | ‖seriesHead m ω‖ < ε / 2} ∩ {ω | ‖seriesTail m ω‖ < ε / 2}) =
      noiseLaw {ω | ‖seriesHead m ω‖ < ε / 2} *
        noiseLaw {ω | ‖seriesTail m ω‖ < ε / 2} :=
    (hindep m).measure_inter_preimage_eq_mul
      {x : C(Time, ℝ) | ‖x‖ < ε / 2} {x : C(Time, ℝ) | ‖x‖ < ε / 2}
      (isOpen_lt continuous_norm continuous_const).measurableSet
      (isOpen_lt continuous_norm continuous_const).measurableSet
  have hp : 0 < noiseLaw
      ({ω | ‖seriesHead m ω‖ < ε / 2} ∩ {ω | ‖seriesTail m ω‖ < ε / 2}) := by
    rw [hi]
    exact ENNReal.mul_pos (ne_of_gt (hhead m (ε / 2) (half_pos hε)))
      (ne_of_gt htailpos)
  apply lt_of_lt_of_le hp
  apply measure_mono_ae
  filter_upwards [ae_bridge_eq_head_add_tail hseries m] with ω hω
  intro h
  rw [hω]
  exact (norm_add_le _ _).trans_lt ((add_lt_add h.1 h.2).trans_eq (by ring))

theorem norm_lt_of_coordinates (x : R3) (ε : ℝ) (hε : 0 < ε)
    (hx : ∀ c, |x c| ≤ ε / 3) : ‖x‖ < ε := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_lt' hε]
  calc
    ∑ c, ‖x c‖ ^ 2 ≤ ∑ _c : Fin 3, (ε / 3) ^ 2 := by
      apply Finset.sum_le_sum
      intro c _
      simpa only [Real.norm_eq_abs] using
        (sq_le_sq₀ (abs_nonneg (x c)) (by positivity : 0 ≤ ε / 3)).2 (hx c)
    _ = 3 * (ε / 3) ^ 2 := by simp
    _ < ε ^ 2 := by nlinarith [sq_pos_of_pos hε]

theorem independent_bridge_small (N : ℕ) (ε : ℝ)
    (hε : 0 < noiseLaw {ω | ‖bridge ω‖ < ε}) :
    0 < independentNoise N {ω | ∀ d, ‖bridge (ω d)‖ < ε} := by
  have : IsProbabilityMeasure noiseLaw := noise_probability
  have he : {ω : Direction N → Noise | ∀ d, ‖bridge (ω d)‖ < ε} =
      Set.pi Set.univ (fun _ => {ω : Noise | ‖bridge ω‖ < ε}) := by
    ext ω
    simp
  unfold independentNoise
  rw [he, Measure.pi_pi]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => ne_of_gt hε)

theorem euclidean_self_small (N : ℕ) (β : Duration) (X : Start N)
    (ε : ℝ) (hε : 0 < ε) (ω : Direction N → Noise)
    (hω : ∀ d, ‖bridge (ω d)‖ < ε / 3 / Real.sqrt (2 * β.val)) :
    ∀ t : Time, ∀ i, ‖euclideanPaths N β X X ω t i - X i‖ < ε := by
  have hs : 0 < Real.sqrt (2 * β.val) :=
    Real.sqrt_pos.2 (mul_pos (by norm_num) β.property)
  intro t i
  apply norm_lt_of_coordinates _ _ hε
  intro c
  have he : (euclideanPaths N β X X ω t i - X i) c =
      Real.sqrt (2 * β.val) * bridge (ω (i,c)) t := by
    simp [euclideanPaths, PiLp.sub_apply]
  rw [he, abs_mul, abs_of_pos hs]
  have hb : |bridge (ω (i,c)) t| < ε / 3 / Real.sqrt (2 * β.val) := by
    exact (ContinuousMap.norm_coe_le_norm _ _).trans_lt (hω (i,c))
  calc
    Real.sqrt (2 * β.val) * |bridge (ω (i,c)) t| ≤
        Real.sqrt (2 * β.val) * (ε / 3 / Real.sqrt (2 * β.val)) :=
      mul_le_mul_of_nonneg_left hb.le hs.le
    _ = ε / 3 := by field_simp

theorem SeriesSmallBallStatement_holds : SFLean.Full.Defs.Paths.SeriesSmallBallStatement := by
  intro hseries htail hhead hindep N β X ε hε
  have hδ : 0 < ε / 3 / Real.sqrt (2 * β.val) :=
    div_pos (div_pos hε (by norm_num))
      (Real.sqrt_pos.2 (mul_pos (by norm_num) β.property))
  have hp := independent_bridge_small N _
    (scalar_bridge_small_ball hseries htail hhead hindep _ hδ)
  change 0 < (independentNoise N).map (euclideanPaths N β X X)
    {x | ∀ t : Time, ∀ i, ‖x t i - X i‖ < ε}
  apply lt_of_lt_of_le hp
  refine le_trans (measure_mono ?_)
    (Measure.le_map_apply (measurable_euclideanPaths N β X X).aemeasurable _)
  intro ω hω
  exact euclidean_self_small N β X ε hε ω hω

end SFLean.Full.W.PATH021
