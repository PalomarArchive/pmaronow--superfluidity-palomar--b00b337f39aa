module

public import SFLean.W.LNX008.Geometry
public import SFLean.W.ARW003.LimitTransforms
public import SFLean.W.ARW004.Polygon
public import SFLean.W.PATH007.AreaBorel
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology BigOperators

namespace SFLean.Full.W.LNX008

open SFLean.Full.NCRI
open SFLean.Full.Defs.Paths (singleLeftSum singleArea cross3 containerParticlePath)

theorem singleLeftSum_scale (m : ℕ) (s : ℝ) (x : Path) :
    singleLeftSum m 0 (s • x) = s^2 • singleLeftSum m 0 x := by
  have he (v w : R3) : cross3 (s • v) (s • w - s • v) =
      s^2 • cross3 v (w-v) := by
    simpa only [smul_zero, add_zero, sub_zero] using
      SFLean.Full.W.ARW004.cross3_similarity_edge v w 0 0 s
  unfold singleLeftSum
  simp only [ContinuousMap.smul_apply, sub_zero, he, ← Finset.smul_sum]
  exact smul_comm _ _ _

theorem singleArea_scale (s : ℝ) (hs : 0 < s) (x : Path) :
    singleArea 0 (s • x) = s^2 • singleArea 0 x := by
  exact SFLean.Full.W.ARW003.singleArea_transform
    (f := fun v : R3 => s^2 • v) (g := fun v : R3 => (s^2)⁻¹ • v)
    (continuous_const_smul (s^2)) (continuous_const_smul ((s^2)⁻¹))
    (fun v => inv_smul_smul₀ (pow_ne_zero 2 hs.ne') v)
    (smul_zero _) (fun m => singleLeftSum_scale m s x)

theorem area_scaledSample (N : ℕ) (s : ℝ) (hs : 0 < s) (x : Sample N) :
    area N (scaledSample s x) = s^2 • area N x := by
  have hpath (i : Fin N) : containerParticlePath N (scaledSample s x).2 i =
      s • containerParticlePath N x.2 i := rfl
  unfold area SFLean.Full.Defs.Paths.area
  simp only [hpath, singleArea_scale s hs, Finset.smul_sum]

theorem measurable_area (N : ℕ) : Measurable (area N) := by
  have hp (i : Fin N) : Measurable (fun x : Sample N => containerParticlePath N x.2 i) := by
    apply ContinuousMap.measurable_iff_eval.2
    intro t
    exact (measurable_pi_apply i).comp
      ((ContinuousMap.measurable_eval t).comp measurable_snd)
  unfold area SFLean.Full.Defs.Paths.area
  exact Finset.measurable_sum _ (fun i _ =>
    (SFLean.Full.W.PATH007.AreaBorelStatement_holds 0).1.comp (hp i))

theorem directionalVariance_scale_map (N : ℕ) (s : ℝ) (hs : 0 < s)
    (μ : Measure (Sample N)) (n : R3) :
    ProbabilityTheory.variance (fun x => inner ℝ n (area N x)) (μ.map (scaledSample s)) =
      s^4 * ProbabilityTheory.variance (fun x => inner ℝ n (area N x)) μ := by
  have hm : Measurable (fun x : Sample N => inner ℝ n (area N x)) :=
    measurable_const.inner (measurable_area N)
  rw [ProbabilityTheory.variance_map hm.aemeasurable (measurable_scaledSample N s).aemeasurable]
  have he : (fun x : Sample N => inner ℝ n (area N x)) ∘ scaledSample s =
      fun x => s^2 * inner ℝ n (area N x) := by
    funext x
    simp only [Function.comp_def, area_scaledSample N s hs, real_inner_smul_right]
  rw [he, ProbabilityTheory.variance_const_mul]
  congr 1
  ring

end SFLean.Full.W.LNX008
