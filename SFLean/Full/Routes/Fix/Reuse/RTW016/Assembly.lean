module

-- Reused proof work from RTW016.
public import SFLean.Full.Routes.GeneralDyadic
public import OAI.Analysis.HardSphere.Paths.Index

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace SFLean.Full.Routes.Fix.Reuse.RTW016

open SFLean.Full.Routes

theorem revealed_le (u : ℕ) : revealed u ≤ (inferInstance : MeasurableSpace Noise) := by
  refine iSup_le fun q => iSup_le fun _ => ?_
  exact (measurable_pi_apply q).comap_le

theorem dyadicPast_le {Ω : Type} [m : MeasurableSpace Ω]
    (G : MeasurableSpace Ω) (N : Ω → Noise) (u : ℕ)
    (hG : G ≤ m) (hN : @Measurable Ω Noise m inferInstance N) : dyadicPast G N u ≤ m := by
  apply sup_le hG
  exact (MeasurableSpace.comap_mono (revealed_le u)).trans hN.comap_le

theorem measurable_transverse (s : ℕ) : Measurable (transverse s) := by
  exact Measurable.of_eval fun j =>
    OAI.HardSphere.DyadicSkeleton.measurable_position j s

theorem densityBound_nonneg (k : ℕ) :
    0 ≤ cdensity ^ 2 * (k : ℝ) ^ (-(3 : ℝ) / 2) := by
  exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem generalDyadicDensity_of_domination
    (hdom : GeneralDyadicDominationStatement)
    (hconvert : ConditionalDensityFromDominationStatement) :
    GeneralDyadicDensityStatement := by
  intro Ω m μ N G hctx u k hk
  exact @hconvert Ω m μ (dyadicPast G N u) (fun ω => transverse (u + k) (N ω))
    (cdensity ^ 2 * (k : ℝ) ^ (-(3 : ℝ) / 2)) hctx.1
    (@dyadicPast_le Ω m G N u hctx.2.2.2.1 hctx.2.1)
    ((measurable_transverse (u + k)).comp hctx.2.1)
    (densityBound_nonneg k) (@hdom Ω m μ N G hctx u k hk)

end SFLean.Full.Routes.Fix.Reuse.RTW016
