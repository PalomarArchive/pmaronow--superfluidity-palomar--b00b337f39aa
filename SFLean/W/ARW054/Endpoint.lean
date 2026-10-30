module

public import SFLean.Full.Area.SeriesNodes
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Abel

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ARW054

open SFLean.Full.Area SFLean.Full.Defs.Paths

lemma measurable_seriesPath : Measurable seriesPath := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i =>
    ((ContinuousMap.measurable_eval t).comp measurable_wienerPath).comp
      (measurable_pi_apply i))

lemma continuous_singleLeftSum (m : ℕ) (a : R3) :
    Continuous (singleLeftSum m a) := by
  unfold singleLeftSum cross3
  fun_prop

def headEndpoint (m : ℕ) (η : Head m → ℝ) : R3 :=
  WithLp.toLp 2 (fun i => η (i, ⟨.inl (), trivial⟩))

lemma measurable_headEndpoint (m : ℕ) : Measurable (headEndpoint m) := by
  exact (WithLp.measurable_toLp 2 _).comp
    (Measurable.of_eval fun i => measurable_pi_apply ((i, ⟨.inl (), trivial⟩) : Head m))

lemma headEndpoint_eq (hs : GaussianSeriesStatement) (m : ℕ) (ξ : Noise3) :
    headEndpoint m (headCoordinates m ξ) = seriesPath ξ oneTime := by
  ext i
  exact ((hs.2.2 (ξ i)).2).symm

lemma tendsto_integral_smul_of_L2 {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (g : α → ℝ) (f : ℕ → α → R3) (F : α → R3)
    (hg : MemLp g 2 μ)
    (hf : ∀ m, Integrable (fun x => g x • f m x) μ)
    (hlim : Tendsto (fun m => eLpNorm (fun x => f m x - F x) 2 μ)
      atTop (𝓝 0)) :
    Tendsto (fun m => ∫ x, g x • f m x ∂μ) atTop (𝓝 (∫ x, g x • F x ∂μ)) := by
  apply tendsto_integral_of_L1' (fun x => g x • F x) (Eventually.of_forall hf)
  have hbound : Tendsto (fun m => eLpNorm g 2 μ *
      eLpNorm (fun x => f m x - F x) 2 μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul hlim (Or.inr hg.eLpNorm_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun _ => zero_le) (fun m => ?_)
  have heq : (fun x => g x • f m x) - (fun x => g x • F x) =
      g • (fun x => f m x - F x) := by
    funext x
    exact (smul_sub (g x) (f m x) (F x)).symm
  rw [heq]
  exact eLpNorm_smul_le_mul_eLpNorm_of_pos (p := 2) (q := 2) zero_lt_one

theorem WienerEndpointOrthogonalityStatement_holds :
    SFLean.Full.Area.WienerEndpointOrthogonalityStatement := by
  intro hconv horth hmom hchord hblocks hcoarse hgrid hinc hmid hs hid g hg hgLp
  have hgNoise : MemLp (fun ξ => g (seriesPath ξ oneTime)) 2 noise3Law :=
    hgLp.comp_of_map measurable_seriesPath.aemeasurable
  have hstep (m : ℕ) :
      Integrable (fun ξ => g (seriesPath ξ oneTime) •
        areaIncrement m 0 (seriesPath ξ)) noise3Law ∧
      (∫ ξ, g (seriesPath ξ oneTime) • areaIncrement m 0 (seriesPath ξ)
        ∂noise3Law) = 0 := by
    have hheadLp : MemLp (fun ξ => (g ∘ headEndpoint m) (headCoordinates m ξ))
        2 noise3Law := by
      simpa only [Function.comp_apply, headEndpoint_eq hs] using hgNoise
    have hhead := horth hmom hchord hblocks hcoarse hgrid hinc hmid hs hid m
      (g ∘ headEndpoint m) (hg.comp (measurable_headEndpoint m)) hheadLp
    have hcoord (i : Fin 3) :
        Integrable (fun ξ => (g (seriesPath ξ oneTime) •
          areaIncrement m 0 (seriesPath ξ)) i) noise3Law ∧
        (∫ ξ, (g (seriesPath ξ oneTime) • areaIncrement m 0 (seriesPath ξ)) i
          ∂noise3Law) = 0 := by
      simpa only [Function.comp_apply, headEndpoint_eq hs, PiLp.smul_apply,
        smul_eq_mul, mul_comm] using hhead i
    refine ⟨Integrable.of_eval_piLp (fun i => (hcoord i).1), ?_⟩
    ext i
    rw [eval_integral_piLp (fun j => (hcoord j).1), (hcoord i).2]
    rfl
  have hfinite (m : ℕ) :
      Integrable (fun ξ => g (seriesPath ξ oneTime) • singleLeftSum m 0 (seriesPath ξ))
        noise3Law ∧
      (∫ ξ, g (seriesPath ξ oneTime) • singleLeftSum m 0 (seriesPath ξ) ∂noise3Law) = 0 := by
    induction m with
    | zero =>
      have heq : (fun ξ => g (seriesPath ξ oneTime) •
          singleLeftSum 0 0 (seriesPath ξ)) =ᵐ[noise3Law] (fun _ => (0 : R3)) := by
        filter_upwards [hinc hmid hs hid] with ξ hξ
        rw [hξ.1, smul_zero]
      exact ⟨(integrable_zero Noise3 R3 noise3Law).congr heq.symm,
        (integral_congr_ae heq).trans (integral_zero _ _)⟩
    | succ m ih =>
      have heq : (fun ξ => g (seriesPath ξ oneTime) •
          singleLeftSum (m+1) 0 (seriesPath ξ)) =
          (fun ξ => g (seriesPath ξ oneTime) • singleLeftSum m 0 (seriesPath ξ)) +
          (fun ξ => g (seriesPath ξ oneTime) • areaIncrement m 0 (seriesPath ξ)) := by
        funext ξ
        simp only [Pi.add_apply, areaIncrement, smul_sub]
        abel
      rw [heq, integral_add' ih.1 (hstep m).1, ih.2, (hstep m).2, add_zero]
      exact ⟨ih.1.add (hstep m).1, rfl⟩
  have hnorm (m : ℕ) :
      eLpNorm (fun ξ => singleLeftSum m 0 (seriesPath ξ) - singleArea 0 (seriesPath ξ))
        2 noise3Law =
      eLpNorm (fun w => singleLeftSum m 0 w - singleArea 0 w) 2 wiener3 := by
    exact (eLpNorm_map_measure
      ((continuous_singleLeftSum m 0).aestronglyMeasurable.sub hconv.2.1.aestronglyMeasurable)
      measurable_seriesPath.aemeasurable).symm
  have hlimit : Tendsto (fun m => ∫ ξ, g (seriesPath ξ oneTime) •
      singleLeftSum m 0 (seriesPath ξ) ∂noise3Law) atTop
      (𝓝 (∫ ξ, g (seriesPath ξ oneTime) • singleArea 0 (seriesPath ξ) ∂noise3Law)) :=
    tendsto_integral_smul_of_L2 noise3Law (fun ξ => g (seriesPath ξ oneTime))
      (fun m ξ => singleLeftSum m 0 (seriesPath ξ))
      (fun ξ => singleArea 0 (seriesPath ξ)) hgNoise (fun m => (hfinite m).1)
      (by simpa only [hnorm] using hconv.2.2)
  have hzero : (∫ ξ, g (seriesPath ξ oneTime) • singleArea 0 (seriesPath ξ) ∂noise3Law) = 0 := by
    apply tendsto_nhds_unique hlimit
    simpa only [(hfinite _).2] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : R3)) atTop (𝓝 0))
  have hint : Integrable (fun w => g (w oneTime) • singleArea 0 w) wiener3 :=
    memLp_one_iff_integrable.mp (hgLp.smul hconv.2.1)
  refine ⟨hint, ?_⟩
  exact (integral_map measurable_seriesPath.aemeasurable hint.aestronglyMeasurable).trans hzero

end SFLean.Full.W.ARW054
