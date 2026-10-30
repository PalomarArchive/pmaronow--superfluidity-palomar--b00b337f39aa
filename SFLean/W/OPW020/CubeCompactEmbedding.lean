module

public import SFLean.W.OPW020.SmoothCompactness
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology ENNReal BigOperators
namespace SFLean.Full.W.OPW020
open SFLean.Full.Operators

lemma scalar_dist_le {N : ℕ} (u v : ContainerJet N) :
    dist (scalar u) (scalar v) ≤ dist u v := by
  simpa only [dist_eq_norm, scalar, PiLp.sub_apply] using
    PiLp.norm_apply_le (u - v) none

/-- Smooth approximation transfers compactness to the completed form domain. -/
theorem closed_cube_subsequence {N : ℕ} (hN : 0 < N) {R a : ℝ} (hR : 0 < R)
    (z : ℕ → closedJetSubmodule N (cube R) a) {C : ℝ} (hC : 0 < C)
    (hb : ∀ j, ‖z j‖ ≤ C) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧ ∃ v : ContainerL2 N,
      Tendsto (fun j => scalar (z (ν j) : ContainerJet N)) atTop (𝓝 v) := by
  have he (j : ℕ) : 0 < 1/((j : ℝ)+1) := by positivity
  have hm (j : ℕ) : (z j : ContainerJet N) ∈ closure (containerSmoothJets N (cube R) a) :=
    (z j).property
  have ha (j : ℕ) := Metric.mem_closure_iff.mp (hm j) _ (he j)
  choose w hw hd using ha
  have hdist (j : ℕ) : dist (w j) (z j : ContainerJet N) < 1/((j : ℝ)+1) := by
    simpa only [dist_comm] using hd j
  have hbound (j : ℕ) : ‖w j‖ ≤ C + 1 := by
    have hn := norm_le_norm_add_const_of_dist_le (hdist j).le
    have hε : 1/((j : ℝ)+1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have hz : ‖(z j : ContainerJet N)‖ ≤ C := hb j
    linarith
  obtain ⟨ν, hν, hc⟩ := smooth_cube_subsequence hN hR w hw (by positivity) hbound
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨ν, hν, v, hv.congr_dist ?_⟩
  apply squeeze_zero (fun _ => dist_nonneg) (fun j => ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hν.tendsto_atTop)
  exact (scalar_dist_le _ _).trans (hdist (ν j)).le

lemma cube_compact_positive {N : ℕ} (hN : 0 < N) {R a : ℝ} (hR : 0 < R) :
    HasCompactFormEmbedding (containerFormDomain N (cube R) a) := by
  classical
  let Q := closedJetSubmodule N (cube R) a
  let J : Q →L[ℂ] ContainerL2 N :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Direction N) => ContainerL2 N) none).comp Q.subtypeL
  refine ⟨Q, closedJetSubmodule_carrier N (cube R) a, ?_⟩
  change IsCompactOperator J
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall J.toLinearMap zero_lt_one).mpr
  apply IsSeqCompact.isCompact
  intro y hy
  have he (j : ℕ) : 0 < 1/((j : ℝ)+1) := by positivity
  have ha (j : ℕ) := Metric.mem_closure_iff.mp (hy j) _ (he j)
  choose w hw hd using ha
  choose z hz hzw using hw
  have hb (j : ℕ) : ‖z j‖ ≤ (1 : ℝ) := by
    simpa only [mem_closedBall, dist_zero_right] using hz j
  obtain ⟨ν, hν, v, hv⟩ := closed_cube_subsequence hN hR z zero_lt_one hb
  have hconv : Tendsto (y ∘ ν) atTop (𝓝 v) := by
    apply hv.congr_dist
    apply squeeze_zero (fun _ => dist_nonneg) (fun j => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hν.tendsto_atTop)
    have hh := (hd (ν j)).le
    rw [← hzw (ν j)] at hh
    change dist (scalar (z (ν j) : ContainerJet N)) (y (ν j)) ≤ _
    rw [dist_comm]
    exact hh
  refine ⟨v, ?_, ν, hν, hconv⟩
  exact isClosed_closure.mem_of_tendsto hconv (Eventually.of_forall (fun j => hy (ν j)))

lemma ambientLaw_zero : ambientLaw 0 = Measure.dirac (0 : Ambient 0) := by
  rw [ambientLaw, (EuclideanSpace.basisFun (Direction 0) ℝ).addHaar_eq_volume,
    volume_euclideanSpace_eq_dirac]

lemma containerL2_zero_finite : FiniteDimensional ℂ (ContainerL2 0) := by
  let : IsFiniteMeasure (ambientLaw 0) := by rw [ambientLaw_zero]; infer_instance
  apply FiniteDimensional.of_surjective (Lp.constₗ 2 (ambientLaw 0) ℂ)
  intro f
  refine ⟨f 0, ?_⟩
  change Lp.const 2 (ambientLaw 0) (f 0) = f
  apply Lp.ext
  filter_upwards [Lp.coeFn_const 2 (ambientLaw 0) (f 0)] with x hx
  simpa only [Function.const_apply, Subsingleton.elim x (0 : Ambient 0)] using hx

/-- Compact scalar embedding of the exact zero-extended symmetric cube form domain. -/
theorem CubeCompactEmbeddingStatement_holds :
    SFLean.Full.Operators.CubeCompactEmbeddingStatement := by
  intro N R a hR
  rcases eq_or_lt_of_le (Nat.zero_le N) with hN | hN
  · subst N
    let := containerL2_zero_finite
    let : LocallyCompactSpace (ContainerL2 0) :=
      LocallyCompactSpace.of_finiteDimensional_of_complete ℂ (ContainerL2 0)
    refine ⟨closedJetSubmodule 0 (cube R) a, closedJetSubmodule_carrier 0 (cube R) a, ?_⟩
    exact isCompactOperator_of_locallyCompactSpace_dom _
  · exact cube_compact_positive hN hR

end SFLean.Full.W.OPW020
