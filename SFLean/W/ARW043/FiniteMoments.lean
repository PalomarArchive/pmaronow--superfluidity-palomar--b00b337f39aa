module

public import SFLean.Full.Area.SeriesLimitNodes
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ARW043
open SFLean.Full.Area SFLean.Full.Defs.Paths

theorem measurable_seriesPath : Measurable seriesPath := by
  let F (b : Fin 3 → C(Time, ℝ)) : Path :=
    ⟨fun s => WithLp.toLp 2 (fun i => b i s), by fun_prop⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : (Fin 3 → C(Time, ℝ)) × Time =>
      WithLp.toLp 2 (fun i => p.1 i p.2))
    fun_prop
  exact hF.measurable.comp
    (Measurable.of_eval fun i => measurable_wienerPath.comp (measurable_pi_apply i))

theorem continuous_singleLeftSum (m : ℕ) (a : R3) : Continuous (singleLeftSum m a) := by
  unfold singleLeftSum cross3 crossProduct
  fun_prop

theorem singleLeftSum_zero_of_start (x : Path) (hx : x zeroTime = 0) :
    singleLeftSum 0 0 x = 0 := by
  have ht : meshTime 0 0 = zeroTime := by ext; norm_num [meshTime, zeroTime]
  simp [singleLeftSum, ht, hx, cross3, crossProduct]

theorem singleLeftSum_telescope (m : ℕ) (x : Path) (hx : x zeroTime = 0) :
    singleLeftSum m 0 x = ∑ r ∈ Finset.range m, areaIncrement r 0 x := by
  unfold areaIncrement
  rw [Finset.sum_range_sub (fun r => singleLeftSum r 0 x) m,
    singleLeftSum_zero_of_start x hx, sub_zero]

theorem increment_mixed_integral (hD : incrementMomentData) (hO : incrementPairData)
    (r s : ℕ) (i j : Fin 3) :
    (∫ ξ, areaIncrement r 0 (seriesPath ξ) i * areaIncrement s 0 (seriesPath ξ) j
      ∂noise3Law) = if r = s then (1/8 : ℝ)*(1/2 : ℝ)^r*delta i j else 0 := by
  rcases lt_trichotomy r s with hrs | rfl | hsr
  · rw [ite_eq_right (Nat.ne_of_lt hrs)]
    exact (hO r s hrs i j).2
  · simpa only [ite_true] using (hD r).2.2 i j
  · rw [ite_eq_right (Nat.ne_of_gt hsr)]
    simpa only [mul_comm] using (hO s r hsr j i).2

theorem geometric_partial_variance (n : ℕ) (d : ℝ) :
    (∑ r ∈ Finset.range n, (1/8 : ℝ)*(1/2 : ℝ)^r*d) =
      (1/4 : ℝ)*(1-(1/2 : ℝ)^n)*d := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

theorem increment_partial_mixed (hD : incrementMomentData) (hO : incrementPairData)
    (l m : ℕ) (hlm : l ≤ m) (i j : Fin 3) :
    (∫ ξ, (∑ r ∈ Finset.range l, areaIncrement r 0 (seriesPath ξ) i) *
      (∑ s ∈ Finset.range m, areaIncrement s 0 (seriesPath ξ) j) ∂noise3Law) =
        (1/4 : ℝ)*(1-(1/2 : ℝ)^l)*delta i j := by
  have hprod (r s : ℕ) : Integrable (fun ξ =>
      areaIncrement r 0 (seriesPath ξ) i * areaIncrement s 0 (seriesPath ξ) j)
      noise3Law := ((hD r).1.eval_piLp i).integrable_mul ((hD s).1.eval_piLp j)
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun r _ => integrable_finsetSum _ (fun s _ => hprod r s))]
  calc
    _ = ∑ r ∈ Finset.range l, (1/8 : ℝ)*(1/2 : ℝ)^r*delta i j := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [integral_finsetSum _ (fun s _ => hprod r s)]
      simp_rw [increment_mixed_integral hD hO]
      have hrm : r ∈ Finset.range m :=
        Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hr) hlm)
      simp [hrm]
    _ = _ := geometric_partial_variance l (delta i j)

theorem increment_partial_centered (hD : incrementMomentData) (n : ℕ) :
    MemLp (fun ξ => ∑ r ∈ Finset.range n, areaIncrement r 0 (seriesPath ξ)) 2 noise3Law ∧
    (∫ ξ, ∑ r ∈ Finset.range n, areaIncrement r 0 (seriesPath ξ) ∂noise3Law) = 0 := by
  let : IsProbabilityMeasure noise3Law := by
    unfold noise3Law noiseLaw
    infer_instance
  refine ⟨memLp_finsetSum _ (fun r _ => (hD r).1), ?_⟩
  rw [integral_finsetSum _ (fun r _ => (hD r).1.integrable (by norm_num))]
  exact Finset.sum_eq_zero (fun r _ => (hD r).2.1)

theorem WienerFiniteMomentPassStatement_holds :
    SFLean.Full.Area.WienerFiniteMomentPassStatement := by
  intro hconv hD hO
  have hstart : ∀ᵐ ξ ∂noise3Law, seriesPath ξ zeroTime = 0 :=
    ae_of_ae_map measurable_seriesPath.aemeasurable (hconv.1.mono fun _ hw => hw.1)
  have htel (m : ℕ) : (fun ξ => singleLeftSum m 0 (seriesPath ξ)) =ᵐ[noise3Law]
      (fun ξ => ∑ r ∈ Finset.range m, areaIncrement r 0 (seriesPath ξ)) :=
    hstart.mono fun ξ hx => singleLeftSum_telescope m (seriesPath ξ) hx
  have hnoise (m : ℕ) : MemLp (fun ξ => singleLeftSum m 0 (seriesPath ξ)) 2 noise3Law ∧
      (∫ ξ, singleLeftSum m 0 (seriesPath ξ) ∂noise3Law) = 0 := by
    obtain ⟨hm, hz⟩ := increment_partial_centered hD m
    exact ⟨MemLp.ae_eq (htel m).symm hm, (integral_congr_ae (htel m)).trans hz⟩
  have hmem (m : ℕ) : MemLp (singleLeftSum m 0) 2 wiener3 :=
    (memLp_map_measure_iff (continuous_singleLeftSum m 0).measurable.aestronglyMeasurable
      measurable_seriesPath.aemeasurable).2 (hnoise m).1
  refine ⟨fun m => ⟨hmem m, ?_⟩, ?_⟩
  · change (∫ w, singleLeftSum m 0 w ∂noise3Law.map seriesPath) = 0
    rw [integral_map measurable_seriesPath.aemeasurable (hmem m).aestronglyMeasurable]
    exact (hnoise m).2
  · intro l m hlm i j
    refine ⟨((hmem l).eval_piLp i).integrable_mul ((hmem m).eval_piLp j), ?_⟩
    change (∫ w, singleLeftSum l 0 w i * singleLeftSum m 0 w j
      ∂noise3Law.map seriesPath) = _
    rw [integral_map (f := fun w => singleLeftSum l 0 w i * singleLeftSum m 0 w j)
      measurable_seriesPath.aemeasurable
      (((hmem l).eval_piLp i).integrable_mul ((hmem m).eval_piLp j)).aestronglyMeasurable]
    calc
      _ = ∫ ξ, (∑ r ∈ Finset.range l, areaIncrement r 0 (seriesPath ξ) i) *
          (∑ s ∈ Finset.range m, areaIncrement s 0 (seriesPath ξ) j) ∂noise3Law := by
        apply integral_congr_ae
        filter_upwards [htel l, htel m] with ξ hl hm
        rw [hl, hm]
        simp only [WithLp.ofLp_sum, Finset.sum_apply]
      _ = _ := increment_partial_mixed hD hO l m hlm i j

end SFLean.Full.W.ARW043
