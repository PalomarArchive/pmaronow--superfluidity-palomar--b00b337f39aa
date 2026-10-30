module

public import SFLean.W.AMM48.Paths
public import SFLean.W.AMM48.Limit

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace SFLean.Full.W.AMM48
open SFLean.Full.Thermal.Slab
open SFLean.Full.Defs.Paths (Time R3 Noise)

theorem regeneratedAt_lintegral (u : ℝ) (μ : Measure SinglePath)
    {s : SinglePath → Time} (hs : Measurable s)
    (f : Time × SinglePath → ℝ≥0∞) (g : SinglePath → ℝ≥0∞)
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ p, f (regeneratedAt u s p).1 * g (regeneratedAt u s p).2 ∂μ.prod noise3) =
      ∫⁻ z, f (s z, stoppedPath z (s z)) *
        (∫⁻ w, g w ∂motion (u*(1-(s z).val)) (z (s z))) ∂μ := by
  have : IsProbabilityMeasure noise3 := noise3_probability
  have hmeas : Measurable (fun p => f (regeneratedAt u s p).1 *
      g (regeneratedAt u s p).2) :=
    (hf.comp (measurable_regeneratedAt u hs).fst).mul
      (hg.comp (measurable_regeneratedAt u hs).snd)
  rw [lintegral_prod _ hmeas.aemeasurable]
  apply lintegral_congr
  intro z
  change (∫⁻ w, f (s z, stoppedPath z (s z)) *
    g (motionPath (u*(1-(s z).val)) (z (s z)) w) ∂noise3) = _
  have hc : Measurable (fun w : Fin 3 → Noise =>
      ((u*(1-(s z).val), z (s z)), w)) := measurable_const.prodMk measurable_id
  have hm : Measurable (motionPath (u*(1-(s z).val)) (z (s z))) :=
    measurable_motionPath.comp hc
  calc
    _ = f (s z, stoppedPath z (s z)) *
        (∫⁻ w, g (motionPath (u*(1-(s z).val)) (z (s z)) w) ∂noise3) :=
      lintegral_const_mul _ (hg.comp hm)
    _ = _ := congrArg (f (s z, stoppedPath z (s z)) * ·) (lintegral_map hg hm).symm

theorem grid_joint_law (hgrid : GridExitMarkovStatement) (u : ℝ) (hu : 0 < u)
    (y : R3) (m : ℕ) [IsFiniteMeasure (motion u y)] :
    (motion u y).map (observedAt (gridExitStop m)) =
      ((motion u y).prod noise3).map (regeneratedAt u (gridExitStop m)) := by
  apply map_pair_eq_of_product_tests _ _
    (measurable_observedAt (measurable_gridExitStop m))
    (measurable_regeneratedAt u (measurable_gridExitStop m))
  intro f g hf hg
  rw [regeneratedAt_lintegral u (motion u y) (measurable_gridExitStop m) f g hf hg]
  exact hgrid m u hu y f g hf hg

theorem exit_joint_law (hprob : FreeLawProbabilityStatement) (hgrid : GridExitMarkovStatement)
    (happrox : ExitStopApproximationStatement) (u : ℝ) (hu : 0 < u) (y : R3) :
    (motion u y).map (observedAt firstExitStop) =
      ((motion u y).prod noise3).map (regeneratedAt u firstExitStop) := by
  have : IsProbabilityMeasure (motion u y) := (hprob u hu y).1
  have : IsProbabilityMeasure noise3 := noise3_probability
  apply map_eq_of_pointwise_limits (motion u y) ((motion u y).prod noise3)
    (fun m => measurable_observedAt (measurable_gridExitStop m))
    (fun m => measurable_regeneratedAt u (measurable_gridExitStop m))
    (measurable_observedAt measurable_firstExitStop)
    (measurable_regeneratedAt u measurable_firstExitStop)
    (observedAt_tendsto happrox) (regeneratedAt_tendsto happrox u)
  intro m
  exact grid_joint_law hgrid u hu y m

theorem ExitMarkovFromGridStatement_holds :
    SFLean.Full.Thermal.Slab.ExitMarkovFromGridStatement := by
  intro hprob hgrid happrox u hu y f g hf hg
  have htest : Measurable (fun p : (Time × SinglePath) × SinglePath => f p.1 * g p.2) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  calc
    (∫⁻ z, f (firstExitStop z, stoppedPath z (firstExitStop z)) *
        g (futurePath z (firstExitStop z)) ∂motion u y) =
        ∫⁻ p, f p.1 * g p.2 ∂(motion u y).map (observedAt firstExitStop) :=
      (lintegral_map htest (measurable_observedAt measurable_firstExitStop)).symm
    _ = ∫⁻ p, f p.1 * g p.2
        ∂((motion u y).prod noise3).map (regeneratedAt u firstExitStop) := by
      rw [exit_joint_law hprob hgrid happrox u hu y]
    _ = ∫⁻ p, f (regeneratedAt u firstExitStop p).1 *
        g (regeneratedAt u firstExitStop p).2 ∂(motion u y).prod noise3 :=
      lintegral_map htest (measurable_regeneratedAt u measurable_firstExitStop)
    _ = _ := regeneratedAt_lintegral u (motion u y) measurable_firstExitStop f g hf hg

end SFLean.Full.W.AMM48
