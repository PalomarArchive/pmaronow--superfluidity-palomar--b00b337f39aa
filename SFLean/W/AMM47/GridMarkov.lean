module

public import SFLean.W.AMM47.GridGeometry

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AMM47
open SFLean.Full.Thermal.Slab
open SFLean.Full.Defs.Paths (Time)

theorem deterministicMarkov_on_past (hdet : DeterministicMarkovStatement)
    (u : ℝ) (hu : 0 < u) (y : SFLean.Full.Defs.Paths.R3) (a : Time)
    (s : Set SinglePath) (hs : MeasurableSet[pastInfo a] s)
    (f : Time × SinglePath → ℝ≥0∞) (g : SinglePath → ℝ≥0∞)
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ z in s, f (a, stoppedPath z a) * g (futurePath z a) ∂motion u y) =
      ∫⁻ z in s, f (a, stoppedPath z a) *
        (∫⁻ w, g w ∂motion (u * (1-a.val)) (z a)) ∂motion u y := by
  obtain ⟨v, hv, rfl⟩ := hs
  let F : SinglePath → ℝ≥0∞ := v.indicator (fun w => f (a, w))
  have hF : Measurable F :=
    (hf.comp (measurable_const.prodMk measurable_id)).indicator hv
  have hind (H : SinglePath → ℝ≥0∞) :
      (fun z => F (stoppedPath z a) * H z) =
        ((fun z => stoppedPath z a) ⁻¹' v).indicator
          (fun z => f (a, stoppedPath z a) * H z) := by
    funext z
    by_cases hz : stoppedPath z a ∈ v <;> simp [F, hz]
  have heq := hdet u hu y a F g hF hg
  rw [hind (fun z => g (futurePath z a)),
    hind (fun z => ∫⁻ w, g w ∂motion (u * (1-a.val)) (z a)),
    lintegral_indicator (hv.preimage (continuous_stoppedPath a).measurable),
    lintegral_indicator (hv.preimage (continuous_stoppedPath a).measurable)] at heq
  exact heq

theorem dyadic_partition_integral (hadapt : ExitStopAdaptedStatement) (m : ℕ)
    (μ : Measure SinglePath) (H : SinglePath → ℝ≥0∞) :
    (∫⁻ z, H z ∂μ) =
      ∑' i : Fin (2^m + 1), ∫⁻ z in {z | dyadicIndex m z = i}, H z ∂μ := by
  have huniv : (⋃ i : Fin (2^m + 1), {z | dyadicIndex m z = i}) = univ := by
    ext z
    simp
  have hdisj : Pairwise (fun i j : Fin (2^m + 1) =>
      Disjoint {z | dyadicIndex m z = i} {z | dyadicIndex m z = j}) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    exact hij (hzi.symm.trans hzj)
  have h := lintegral_iUnion (μ := μ) (dyadic_fiber_measurable hadapt m) hdisj H
  simpa only [huniv, Measure.restrict_univ] using h

theorem GridMarkovFromDeterministicStatement_holds :
    SFLean.Full.Thermal.Slab.GridMarkovFromDeterministicStatement := by
  intro hdet hadapt m u hu y f g hf hg
  rw [dyadic_partition_integral hadapt m, dyadic_partition_integral hadapt m]
  apply tsum_congr
  intro i
  have hs := dyadic_fiber_measurable hadapt m i
  have htime (z : SinglePath) (hz : z ∈ {z | dyadicIndex m z = i}) :
      gridExitStop m z = dyadicTime m i := by
    rw [gridExitStop_eq, hz]
  calc
    _ = ∫⁻ z in {z | dyadicIndex m z = i},
        f (dyadicTime m i, stoppedPath z (dyadicTime m i)) *
          g (futurePath z (dyadicTime m i)) ∂motion u y := by
      apply setLIntegral_congr_fun hs
      intro z hz
      dsimp only
      rw [htime z hz]
    _ = ∫⁻ z in {z | dyadicIndex m z = i},
        f (dyadicTime m i, stoppedPath z (dyadicTime m i)) *
          (∫⁻ w, g w ∂motion (u * (1-(dyadicTime m i).val))
            (z (dyadicTime m i))) ∂motion u y :=
      deterministicMarkov_on_past hdet u hu y (dyadicTime m i) _
        (dyadic_fiber_past hadapt m i) f g hf hg
    _ = _ := by
      apply setLIntegral_congr_fun hs
      intro z hz
      dsimp only
      rw [htime z hz]

end SFLean.Full.W.AMM47
