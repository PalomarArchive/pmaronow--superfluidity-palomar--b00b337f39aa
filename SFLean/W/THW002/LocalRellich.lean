module

public import SFLean.W.THW002.SmoothCompactness

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff

namespace SFLean.Full.W.THW002
open SFLean.Full.Thermal.Energy

lemma cubeJet_norm_le_one {j : ℕ} {c : Point} {l : ℝ} (u : CubeJet j c l)
    (hu : ‖u.1‖^2 + ∑ p : Direction j, ‖u.2 p‖^2 ≤ 1) : ‖u‖ ≤ 1 := by
  rw [norm_prod_le_iff]
  have hsum : 0 ≤ ∑ p : Direction j, ‖u.2 p‖^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  constructor
  · nlinarith [norm_nonneg u.1]
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro p
    have hp : ‖u.2 p‖^2 ≤ ∑ q : Direction j, ‖u.2 q‖^2 :=
      Finset.single_le_sum (fun q _ => sq_nonneg ‖u.2 q‖) (Finset.mem_univ p)
    nlinarith [norm_nonneg (u.2 p), sq_nonneg ‖u.1‖]

theorem cubeH1_bounded_subsequence {j : ℕ} [NeZero j] (c : Point) {l C : ℝ}
    (hl : 0 < l) (hC : 0 < C) (u : ℕ → CubeJet j c l)
    (hu : ∀ n, u n ∈ cubeH1 j c l) (hb : ∀ n, ‖u n‖ ≤ C) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧ ∃ v : CubeScalar j c l,
      Tendsto (fun n => (u (ν n)).1) atTop (𝓝 v) := by
  have he (n : ℕ) : 0 < 1/((n : ℝ)+1) := by positivity
  have ha (n : ℕ) := Metric.mem_closure_iff.mp (hu n) _ (he n)
  choose w hw hd using ha
  choose f hf hm hder heq using hw
  have hdist (n : ℕ) : dist (w n) (u n) < 1/((n : ℝ)+1) := by
    simpa only [dist_comm] using hd n
  have hbound (n : ℕ) :
      ‖((hm n).toLp (f n), fun p => (hder n p).toLp (derivative j (f n) p))‖ ≤ C+1 := by
    rw [← heq n]
    have hn := norm_le_norm_add_const_of_dist_le (hdist n).le
    have he1 : 1/((n : ℝ)+1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith [hb n]
  obtain ⟨ν, hν, hc⟩ := cube_smooth_subsequence c hl (by positivity : 0 < C+1)
    f hf hm hder hbound
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨ν, hν, v, hv.congr_dist ?_⟩
  have hzero : Tendsto (fun n : ℕ => 1/((ν n : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hν.tendsto_atTop
  apply squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hzero
  rw [dist_eq_norm]
  change ‖(((hm (ν n)).toLp (f (ν n)),
    fun p => (hder (ν n) p).toLp (derivative j (f (ν n)) p)) - u (ν n)).1‖ ≤ _
  apply (norm_fst_le _).trans
  rw [← heq (ν n), ← dist_eq_norm]
  exact (hdist (ν n)).le

theorem localRellich_zero (c : Point) (l : ℝ) :
    IsCompact (closure (Prod.fst ''
      {u : CubeJet 0 c l | u ∈ cubeH1 0 c l ∧
        ‖u.1‖^2 + ∑ p : Direction 0, ‖u.2 p‖^2 ≤ 1})) := by
  let : FiniteDimensional ℂ (CubeScalar 0 c l) := cubeScalar_zero_finiteDimensional c l
  let : ProperSpace (CubeScalar 0 c l) := FiniteDimensional.proper ℂ _
  apply (isCompact_closedBall (0 : CubeScalar 0 c l) 1).of_isClosed_subset isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  rintro _ ⟨u, hu, rfl⟩
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    (norm_fst_le u).trans (cubeJet_norm_le_one u hu.2)

theorem LocalRellichStatement_holds : SFLean.Full.Thermal.Energy.LocalRellichStatement := by
  intro j c l hl
  cases j with
  | zero => exact localRellich_zero c l
  | succ j =>
    let : NeZero (j+1) := ⟨Nat.succ_ne_zero j⟩
    apply IsSeqCompact.isCompact
    intro y hy
    have he (n : ℕ) : 0 < 1/((n : ℝ)+1) := by positivity
    have ha (n : ℕ) := Metric.mem_closure_iff.mp (hy n) _ (he n)
    choose w hw hd using ha
    choose u hu heq using hw
    have hb (n : ℕ) : ‖u n‖ ≤ 1 := cubeJet_norm_le_one (u n) (hu n).2
    obtain ⟨ν, hν, v, hv⟩ := cubeH1_bounded_subsequence c hl zero_lt_one u
      (fun n => (hu n).1) hb
    have ht : Tendsto (y ∘ ν) atTop (𝓝 v) := by
      apply hv.congr_dist
      apply squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hν.tendsto_atTop)
      have hh := (hd (ν n)).le
      rw [← heq (ν n)] at hh
      simpa only [Function.comp_apply, dist_comm] using hh
    refine ⟨v, ?_, ν, hν, ht⟩
    exact isClosed_closure.mem_of_tendsto ht (Eventually.of_forall (fun n => hy (ν n)))

end SFLean.Full.W.THW002
