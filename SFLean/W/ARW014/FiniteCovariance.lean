module

public import SFLean.Full.Area.MomentNodes
public import SFLean.Full.Defs.Paths.OAIBridge
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ARW014
open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem left_sum_zero_of_start (X : R3) (x : Path) (hx : x zeroTime = X) :
    singleLeftSum 0 X x = 0 := by
  have hzero : meshTime 0 0 = zeroTime := by
    apply Subtype.ext
    norm_num [meshTime, zeroTime]
  simp only [singleLeftSum, pow_zero, Finset.sum_range_one, hzero, hx, sub_self]
  ext i
  fin_cases i <;> simp [cross3, crossProduct]

theorem bridge_start (t : Duration) (X Y : R3) :
    ∀ᵐ x ∂singleBridge t X Y, x zeroTime = X := by
  have hmap : Measurable (fun z : ContainerPath 1 => containerParticlePath 1 z 0) := by
    apply Continuous.measurable
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ContainerPath 1 × Time => p.1 p.2 0)
    fun_prop
  apply (ae_map_iff hmap.aemeasurable
    (measurableSet_eq_fun (ContinuousMap.measurable_eval zeroTime) measurable_const)).2
  filter_upwards [(SFLean.Full.Defs.Paths.OAIBridge.euclidean_endpoint 1 t
    (fun _ => X) (fun _ => Y)).2] with z hz
  exact congrArg (fun v : Start 1 => v 0) hz.1

theorem left_sum_eq_sum_increments (X : R3) (x : Path) (hx : x zeroTime = X)
    (m : ℕ) : singleLeftSum m X x = ∑ l ∈ Finset.range m, areaIncrement l X x := by
  induction m with
  | zero => simpa only [Finset.range_zero, Finset.sum_empty] using left_sum_zero_of_start X x hx
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [areaIncrement, add_sub_cancel]

theorem integral_sum_products {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : ℕ → α → R3) (hf : ∀ l, MemLp (f l) 2 μ)
    (horth : ∀ l k : ℕ, l < k → ∀ i j : Fin 3,
      (∫ x, f l x i * f k x j ∂μ) = 0) (m : ℕ) (i j : Fin 3) :
    (∫ x, (∑ l ∈ Finset.range m, f l x) i * (∑ k ∈ Finset.range m, f k x) j ∂μ) =
      ∑ l ∈ Finset.range m, ∫ x, f l x i * f l x j ∂μ := by
  classical
  have hint (l k : ℕ) : Integrable (fun x => f l x i * f k x j) μ :=
    (hf l |>.eval_piLp i).integrable_mul (hf k |>.eval_piLp j)
  calc
    _ = ∫ x, ∑ l ∈ Finset.range m, ∑ k ∈ Finset.range m, f l x i * f k x j ∂μ := by
      apply integral_congr_ae
      apply ae_of_all
      intro x
      simp only [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ l ∈ Finset.range m, ∑ k ∈ Finset.range m,
        ∫ x, f l x i * f k x j ∂μ := by
      rw [integral_finsetSum _ (fun l _ => integrable_finsetSum _ (fun k _ => hint l k))]
      apply Finset.sum_congr rfl
      intro l hl
      exact integral_finsetSum _ (fun k _ => hint l k)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro l hl
      apply Finset.sum_eq_single l
      · intro k hk hkl
        rcases lt_or_gt_of_ne hkl with hlt | hgt
        · simpa only [mul_comm] using horth k l hlt j i
        · exact horth l k hgt i j
      · intro hnot
        exact (hnot hl).elim

theorem sum_bridge_increment_covariance (t : Duration) (d : R3) (m : ℕ) (i j : Fin 3) :
    (∑ l ∈ Finset.range m, bridgeIncrementCovariance t d l i j) =
      t.val^2*((1/3 : ℝ)-(1/2 : ℝ)^m+(2/3 : ℝ)*(1/4 : ℝ)^m)*delta i j +
        (t.val/6)*(1-(1/4 : ℝ)^m)*(‖d‖^2*delta i j-d i*d j) := by
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero]
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [bridgeIncrementCovariance, pow_succ]
    ring

theorem BridgeFiniteCovarianceStatement_holds :
    SFLean.Full.Area.BridgeFiniteCovarianceStatement := by
  intro hmid hident hchord hinc horth t X d m
  have hprob : IsProbabilityMeasure (singleBridge t X (X+d)) := by
    unfold singleBridge normalizedEuclideanBridge independentNoise noiseLaw
    infer_instance
  let := hprob
  have hmem (l : ℕ) : MemLp (areaIncrement l X) 2 (singleBridge t X (X+d)) :=
    (hinc hmid hident hchord t X d l).1
  have hmean (l : ℕ) : (∫ x, areaIncrement l X x ∂singleBridge t X (X+d)) = 0 :=
    (hinc hmid hident hchord t X d l).2.1
  have hrep : singleLeftSum m X =ᵐ[singleBridge t X (X+d)]
      (fun x => ∑ l ∈ Finset.range m, areaIncrement l X x) := by
    filter_upwards [bridge_start t X (X+d)] with x hx
    exact left_sum_eq_sum_increments X x hx m
  have hs := memLp_finsetSum (Finset.range m) (fun l _ => hmem l)
  refine ⟨(memLp_congr_ae hrep).2 hs, ?_, ?_⟩
  · rw [integral_congr_ae hrep,
      integral_finsetSum _ (fun l _ => (hmem l).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))]
    simp only [hmean, Finset.sum_const_zero]
  · intro i j
    calc
      _ = ∫ x, (∑ l ∈ Finset.range m, areaIncrement l X x) i *
          (∑ l ∈ Finset.range m, areaIncrement l X x) j ∂singleBridge t X (X+d) := by
        apply integral_congr_ae
        filter_upwards [hrep] with x hx
        rw [hx]
      _ = ∑ l ∈ Finset.range m,
          ∫ x, areaIncrement l X x i * areaIncrement l X x j ∂singleBridge t X (X+d) :=
        integral_sum_products _ (fun l => areaIncrement l X) hmem
          (fun l k hlk i j => (horth hmid hident hchord hinc t X d l k hlk i j).2) m i j
      _ = ∑ l ∈ Finset.range m, bridgeIncrementCovariance t d l i j := by
        apply Finset.sum_congr rfl
        intro l hl
        exact (hinc hmid hident hchord t X d l).2.2 i j
      _ = _ := sum_bridge_increment_covariance t d m i j

end SFLean.Full.W.ARW014
