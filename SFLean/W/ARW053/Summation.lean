module

public import SFLean.Full.Area.SeriesNodes
public import SFLean.Full.Area.AlgebraProofs
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ARW053

open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem norm_toLp_sq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → R3) (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

theorem measurable_seriesPath (hseries : GaussianSeriesStatement) :
    Measurable seriesPath := by
  let F (b : Fin 3 → C(Time, ℝ)) : Path :=
    ⟨fun t => WithLp.toLp 2 (fun i => b i t), by fun_prop⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : (Fin 3 → C(Time, ℝ)) × Time =>
      WithLp.toLp 2 (fun i => p.1 i p.2))
    fun_prop
  exact hF.measurable.comp (Measurable.of_eval fun i =>
    hseries.1.comp (measurable_pi_apply i))

theorem seriesPath_zero (hseries : GaussianSeriesStatement) (ξ : Noise3) :
    seriesPath ξ zeroTime = 0 := by
  ext i
  exact (hseries.2.2 (ξ i)).1

theorem singleLeftSum_zero (x : Path) (hx : x zeroTime = 0) :
    singleLeftSum 0 0 x = 0 := by
  simp only [singleLeftSum, pow_zero, Finset.sum_range_one, zero_add,
    (mesh_endpoints 0).1, hx, sub_self]
  simp [cross3, crossProduct]

theorem sum_increments (x : Path) (hx : x zeroTime = 0) (m : ℕ) :
    (∑ n ∈ Finset.range m, areaIncrement n 0 x) = singleLeftSum m 0 x := by
  simp only [areaIncrement]
  rw [Finset.sum_range_sub (fun n => singleLeftSum n 0 x),
    singleLeftSum_zero x hx, sub_zero]

theorem summable_L2_norms {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : ℕ → α → R3) (hf : ∀ n, MemLp (f n) 2 μ)
    (he : ∀ n, (∫ x, ‖f n x‖ ^ 2 ∂μ) = (3/8 : ℝ) * (1/2 : ℝ)^n) :
    Summable (fun n => ‖(hf n).toLp (f n)‖) := by
  have hr : Real.sqrt (1/2 : ℝ) < 1 := by
    exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _)
    (fun n => ?_) (summable_geometric_of_lt_one (Real.sqrt_nonneg _) hr)
  have hn := norm_toLp_sq μ (f n) (hf n)
  rw [he n] at hn
  have hp : (Real.sqrt (1/2 : ℝ)^n)^2 = (1/2 : ℝ)^n := by
    rw [← pow_mul, Nat.mul_comm n 2, pow_mul, Real.sq_sqrt (by norm_num)]
  have hn0 := norm_nonneg ((hf n).toLp (f n))
  have hp0 := pow_nonneg (Real.sqrt_nonneg (1/2 : ℝ)) n
  have hg := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) n
  nlinarith

theorem tsum_L2_limit {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : ℕ → α → R3) (hf : ∀ n, MemLp (f n) 2 μ)
    (hs : Summable (fun n => ‖(hf n).toLp (f n)‖)) :
    MemLp (fun x => ∑' n, f n x) 2 μ ∧
      Tendsto (fun m => eLpNorm (fun x =>
        (∑ n ∈ Finset.range m, f n x) - ∑' n, f n x) 2 μ) atTop (𝓝 0) := by
  let F (n : ℕ) : Lp R3 2 μ := (hf n).toLp (f n)
  have hF : Summable F := hs.of_norm
  have hFin : ∑' n, ‖F n‖ₑ ≠ ∞ := tsum_enorm_ne_top_iff_summable_norm.2 hs
  have hFn : ∀ᵐ x ∂μ, ∀ n, F n x = f n x :=
    ae_all_iff.2 (fun n => (hf n).coeFn_toLp)
  have hg : ⇑(∑' n, F n) =ᵐ[μ] (fun x => ∑' n, f n x) := by
    filter_upwards [Lp.coeFn_tsum hFin, hFn] with x hx h'x
    exact hx.trans (tsum_congr h'x)
  have hmem : MemLp (fun x => ∑' n, f n x) 2 μ :=
    MemLp.ae_eq hg (Lp.memLp (∑' n, F n))
  have hsum (m : ℕ) :
      ⇑(∑ n ∈ Finset.range m, F n) =ᵐ[μ]
        (fun x => ∑ n ∈ Finset.range m, f n x) := by
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range m) F, hFn] with x hx h'x
    exact hx.trans (Finset.sum_congr rfl (fun n _ => h'x n))
  refine ⟨hmem, ?_⟩
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'
    (fun m => ∑ n ∈ Finset.range m, F n) (∑' n, F n)).1 hF.tendsto_sum_tsum_nat
  apply ht.congr
  intro m
  exact eLpNorm_congr_ae ((hsum m).sub hg)

theorem SummationLimitStatement_holds : SFLean.Full.Area.SummationLimitStatement := by
  intro hborel href hseries henergy habs
  let f (m : ℕ) (ξ : Noise3) := areaIncrement m 0 (seriesPath ξ)
  have hf (m : ℕ) : MemLp (f m) 2 noise3Law := (henergy m).1
  have he (m : ℕ) : (∫ ξ, ‖f m ξ‖ ^ 2 ∂noise3Law) =
      (3/8 : ℝ) * (1/2 : ℝ)^m := (henergy m).2
  obtain ⟨hmem, hlim⟩ := tsum_L2_limit noise3Law f hf
    (summable_L2_norms noise3Law f hf he)
  have hpoint : ∀ᵐ ξ ∂noise3Law,
      Tendsto (fun m => singleLeftSum m 0 (seriesPath ξ))
        atTop (𝓝 (∑' n, f n ξ)) := by
    filter_upwards [habs] with ξ hξ
    have hs : Summable (fun n => f n ξ) := hξ.of_norm
    simpa only [f, sum_increments _ (seriesPath_zero hseries ξ)] using
      hs.tendsto_sum_tsum_nat
  have heq : (fun ξ => ∑' n, f n ξ) =ᵐ[noise3Law]
      (fun ξ => singleArea 0 (seriesPath ξ)) := by
    filter_upwards [hpoint] with ξ hξ
    exact (singleArea_eq_of_tendsto hξ).symm
  have harea : MemLp (singleArea 0) 2 wiener3 := by
    apply (memLp_map_measure_iff (hborel 0).1.aestronglyMeasurable
      (measurable_seriesPath hseries).aemeasurable).2
    exact MemLp.ae_eq heq hmem
  have hc : ∀ᵐ w ∂wiener3, converges 0 w := by
    apply (ae_map_iff (measurable_seriesPath hseries).aemeasurable (hborel 0).2).2
    filter_upwards [hpoint] with ξ hξ using ⟨_, hξ⟩
  have hz : ∀ᵐ w ∂wiener3, w zeroTime = 0 := by
    apply (ae_map_iff (measurable_seriesPath hseries).aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval zeroTime) measurable_const)).2
    exact ae_of_all _ (seriesPath_zero hseries)
  refine ⟨?_, harea, ?_⟩
  · filter_upwards [hc, hz] with w hw hw0
    exact ⟨hw0, fun a => singleArea_tendsto ((limit_reference href 0 a w).1.mpr hw)⟩
  · have hlim' : Tendsto (fun m => eLpNorm (fun ξ =>
        singleLeftSum m 0 (seriesPath ξ) - singleArea 0 (seriesPath ξ)) 2 noise3Law)
        atTop (𝓝 0) := by
      apply hlim.congr
      intro m
      apply eLpNorm_congr_ae
      filter_upwards [heq] with ξ hξ
      rw [hξ]
      exact congrArg (fun v => v - singleArea 0 (seriesPath ξ))
        (sum_increments _ (seriesPath_zero hseries ξ) m)
    apply hlim'.congr
    intro m
    symm
    apply eLpNorm_map_measure
    · apply AEStronglyMeasurable.sub
      · exact (by
          unfold singleLeftSum cross3
          fun_prop : Continuous (singleLeftSum m 0)).measurable.aestronglyMeasurable
      · exact (hborel 0).1.aestronglyMeasurable
    · exact (measurable_seriesPath hseries).aemeasurable

end SFLean.Full.W.ARW053
