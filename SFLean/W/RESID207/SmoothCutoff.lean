module

public import SFLean.W.RESID207.CutoffApproximation

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical MeasureTheory Set Filter
open scoped NNReal ENNReal Topology ContDiff BigOperators

namespace SFLean.Full.W.RESID207
open Thermal.Energy Thermal.Spatial ACAL25

def transitionBump : ContDiffBump (0 : ℝ) where
  rIn := 1/4
  rOut := 1/2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

theorem smooth_periodic_approximation {g : Geometry} {f : Point → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hp : pointPeriodic g f) :
    ∃ h : Point → ℝ, ContDiff ℝ ∞ h ∧ LipschitzWith K h ∧ pointPeriodic g h ∧
      ∀ x, dist (h x) (f x) ≤ 1/8 := by
  let := (show euclideanLaw.IsAddHaarMeasure by dsimp [euclideanLaw, realLaw]; infer_instance)
  let δ : ℝ := (8*((K : ℝ)+1))⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let φ : ContDiffBump (0 : Point) :=
    { rIn := δ/2
      rOut := δ
      rIn_pos := half_pos hδ
      rIn_lt_rOut := half_lt_self hδ }
  refine ⟨ACAL40.mollified euclideanLaw φ f,
    ACAL40.mollified_smooth _ _ hf.continuous,
    ACAL40.mollified_lipschitz _ _ hf, mollified_pointPeriodic hp φ, ?_⟩
  intro x
  apply φ.dist_normed_convolution_le hf.continuous.aestronglyMeasurable
  intro y hy
  have hdist : dist y x < δ := hy
  have h := hf.dist_le_mul y x
  have he : δ * (8*((K : ℝ)+1)) = 1 :=
    inv_mul_cancel₀ (by positivity)
  nlinarith [dist_nonneg (x := y) (y := x), K.coe_nonneg]

theorem smoothCentralCutoff (g : Geometry) (A : Finset Site) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) :
    ∃ m : Point → ℝ, ContDiff ℝ ∞ m ∧ pointPeriodic g m ∧
      (∃ K, LipschitzWith K m) ∧ (∀ x, m x ∈ Icc 0 1) ∧
      (∀ x ∈ ACAL28.closedCentral g A a, m x = 1) ∧
      tsupport m ⊆ centralRegion g A b := by
  let c : ℝ := (a+b)/2
  have hac : a < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  obtain ⟨h, hhs, hhL, hhp, hh⟩ := smooth_periodic_approximation
    (centralRamp_lipschitz g A a c) (centralRamp_periodic g A a c)
  let m : Point → ℝ := fun x => 1 - transitionBump (h x)
  have hmS : ContDiff ℝ ∞ m := contDiff_const.sub (transitionBump.contDiff.comp hhs)
  obtain ⟨B, hB⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    transitionBump.hasCompactSupport (transitionBump.contDiff (n := ⊤)) (by simp)
  refine ⟨m, hmS, ?_, ⟨_, (LipschitzWith.const (1 : ℝ)).sub (hB.comp hhL)⟩, ?_, ?_, ?_⟩
  · cases g with
    | container U => trivial
    | torus L => exact fun z x => congrArg (fun t => 1 - transitionBump t) (hhp z x)
  · intro x
    exact ⟨sub_nonneg.mpr transitionBump.le_one, sub_le_self _ transitionBump.nonneg⟩
  · intro x hx
    have hf := centralRamp_one_le g A ha hac hx
    have he := hh x
    rw [Real.dist_eq] at he
    have hbound : (1:ℝ)/2 ≤ dist (h x) 0 := by
      rw [Real.dist_eq, sub_zero]
      linarith [(abs_le.mp he).1, le_abs_self (h x)]
    change 1 - transitionBump (h x) = 1
    rw [transitionBump.zero_of_le_dist hbound, sub_zero]
  · refine subset_trans ?_
      (ACAL28.closedCentral_subset_centralRegion g A hcb)
    apply closure_minimal ?_ (ACAL28.closedCentral_isClosed g A c)
    intro x hx
    by_contra hn
    have hf := centralRamp_zero g A ha hac hn
    have he := hh x
    rw [hf, Real.dist_eq, sub_zero] at he
    have hball : h x ∈ Metric.closedBall (0 : ℝ) transitionBump.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact he.trans (by norm_num [transitionBump])
    exact hx (by change 1 - transitionBump (h x) = 0; rw [transitionBump.one_of_mem_closedBall hball]; ring)

end SFLean.Full.W.RESID207
