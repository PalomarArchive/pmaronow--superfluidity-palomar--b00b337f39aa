module

public import SFLean.Full.Defs.Paths.AreaNodes
public import SFLean.Full.Defs.Paths.OAIBridge
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.PATH004

open SFLean.Full.Defs.Paths

theorem norm_cross3_le (v w : R3) : ‖cross3 v w‖ ≤ ‖v‖ * ‖w‖ := by
  have h : ‖cross3 v w‖ ^ 2 = ‖v‖ ^ 2 * ‖w‖ ^ 2 -
      (v 0 * w 0 + v 1 * w 1 + v 2 * w 2) ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, cross3, cross_apply]
    ring
  nlinarith [sq_nonneg (v 0 * w 0 + v 1 * w 1 + v 2 * w 2),
    norm_nonneg (cross3 v w), mul_nonneg (norm_nonneg v) (norm_nonneg w)]

theorem continuous_cross3 : Continuous (fun p : R3 × R3 => cross3 p.1 p.2) := by
  unfold cross3
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  change Continuous (fun p : R3 × R3 =>
    ![p.1 1 * p.2 2 - p.1 2 * p.2 1, p.1 2 * p.2 0 - p.1 0 * p.2 2,
      p.1 0 * p.2 1 - p.1 1 * p.2 0])
  fun_prop

theorem eLpNorm_two_sq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → R3) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num) hf
  simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using h

theorem continuous_singleLeftSum (m : ℕ) (x₀ : R3) : Continuous (singleLeftSum m x₀) := by
  unfold singleLeftSum
  refine Continuous.smul (f := fun _ : C(Time, R3) => (1/2 : ℝ)) continuous_const ?_
  apply continuous_finsetSum
  intro k hk
  exact continuous_cross3.comp (by fun_prop : Continuous (fun z : C(Time, R3) =>
    (z (meshTime m k) - x₀, z (meshTime m (k+1)) - z (meshTime m k))))

theorem singleLeftSum_zero (x₀ : R3) (z : C(Time, R3)) :
    singleLeftSum 0 x₀ z = (1/2 : ℝ) • cross3 (z zeroTime - x₀)
      (z oneTime - z zeroTime) := by
  have hz : meshTime 0 0 = zeroTime := by ext; norm_num [meshTime, zeroTime]
  have ho : meshTime 0 1 = oneTime := by ext; norm_num [meshTime, oneTime]
  simp [singleLeftSum, hz, ho]

theorem singleBridge_endpoints (β : Duration) (x y : R3) :
    IsProbabilityMeasure (singleBridge β x y) ∧
      ∀ᵐ z ∂singleBridge β x y, z zeroTime = x ∧ z oneTime = y := by
  have h := OAIBridge.euclidean_endpoint 1 β (fun _ => x) (fun _ => y)
  let := h.1
  have hmeas : Measurable (fun z : ContainerPath 1 => containerParticlePath 1 z 0) := by
    apply Continuous.measurable
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ContainerPath 1 × Time => p.1 p.2 0)
    fun_prop
  refine ⟨by unfold singleBridge; infer_instance, ?_⟩
  apply (ae_map_iff hmeas.aemeasurable ?_).2
  · filter_upwards [h.2] with z hz
    exact ⟨congrFun hz.1 0, congrFun hz.2 0⟩
  · exact (measurableSet_eq_fun (ContinuousMap.measurable_eval zeroTime) measurable_const).inter
      (measurableSet_eq_fun (ContinuousMap.measurable_eval oneTime) measurable_const)

theorem initial_eLpNorm_bound (β : Duration) (R : ℝ) (hR : 0 < R) (x y x₀ : R3)
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (hx₀ : ‖x₀‖ ≤ R) :
    eLpNorm (singleLeftSum 0 x₀) 2 (singleBridge β x y) ≤ ENNReal.ofReal (2*R^2) := by
  let := (singleBridge_endpoints β x y).1
  have hb : ∀ᵐ z ∂singleBridge β x y, ‖singleLeftSum 0 x₀ z‖ ≤ 2*R^2 := by
    filter_upwards [(singleBridge_endpoints β x y).2] with z hz
    rw [singleLeftSum_zero, hz.1, hz.2, norm_smul, Real.norm_eq_abs]
    norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
    have h1 : ‖x-x₀‖ ≤ 2*R := (norm_sub_le x x₀).trans (by linarith)
    have h2 : ‖y-x‖ ≤ 2*R := (norm_sub_le y x).trans (by linarith)
    calc
      (1/2 : ℝ)*‖cross3 (x-x₀) (y-x)‖ ≤ (1/2 : ℝ)*((2*R)*(2*R)) :=
        mul_le_mul_of_nonneg_left ((norm_cross3_le _ _).trans
          (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))) (by norm_num)
      _ = 2*R^2 := by ring
  simpa using eLpNorm_le_of_ae_bound (p := 2)
    (continuous_singleLeftSum 0 x₀).measurable.aestronglyMeasurable hb

theorem eLpNorm_increment_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → R3) (hf : AEStronglyMeasurable f μ)
    (D : ℝ) (hD : 0 ≤ D) (m : ℕ)
    (h : (∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂μ) ≤
      ENNReal.ofReal (D * (1/2 : ℝ)^m)) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal (Real.sqrt D * (3/4 : ℝ)^m) := by
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).1
  simp only [ENNReal.rpow_two]
  rw [eLpNorm_two_sq μ f hf, ← ENNReal.ofReal_pow (by positivity)]
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hp : (1/2 : ℝ)^m ≤ ((3/4 : ℝ)^m)^2 := by
    rw [← pow_mul, Nat.mul_comm m 2, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) m
  rw [mul_pow, Real.sq_sqrt hD]
  exact mul_le_mul_of_nonneg_left hp hD

theorem sum_three_quarters_le (n : ℕ) :
    (∑ m ∈ Finset.range n, (3/4 : ℝ)^m) ≤ 4 := by
  have h := geom_sum_mul_neg (3/4 : ℝ) n
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3/4) n]

theorem eLpNorm_le_of_increment_bounds {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : ℕ → α → R3) (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hbase : eLpNorm (f 0) 2 μ ≤ ENNReal.ofReal B)
    (hinc : ∀ m, (∫⁻ z, ENNReal.ofReal (‖f (m+1) z - f m z‖ ^ 2) ∂μ) ≤
      ENNReal.ofReal (D*(1/2 : ℝ)^m)) (n : ℕ) :
    eLpNorm (f n) 2 μ ≤ ENNReal.ofReal (B + 4*Real.sqrt D) := by
  have hsum : ∀ n, eLpNorm (f n) 2 μ ≤
      ENNReal.ofReal (B + Real.sqrt D * ∑ m ∈ Finset.range n, (3/4 : ℝ)^m) := by
    intro n
    induction n with
    | zero => simpa using hbase
    | succ n ih =>
      have heq : f (n+1) = f n + (f (n+1) - f n) := by
        ext z
        simp
      calc
        eLpNorm (f (n+1)) 2 μ ≤ eLpNorm (f n) 2 μ +
            eLpNorm (fun z => f (n+1) z - f n z) 2 μ := by
          conv_lhs => rw [heq]
          exact eLpNorm_add_le (p := 2) (by norm_num)
        _ ≤ ENNReal.ofReal (B + Real.sqrt D * ∑ m ∈ Finset.range n, (3/4 : ℝ)^m) +
            ENNReal.ofReal (Real.sqrt D * (3/4 : ℝ)^n) :=
          add_le_add ih (eLpNorm_increment_le μ _ ((hf (n+1)).sub (hf n)) D hD n (hinc n))
        _ = ENNReal.ofReal
            (B + Real.sqrt D * ∑ m ∈ Finset.range (n+1), (3/4 : ℝ)^m) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), Finset.sum_range_succ]
          congr 1
          ring
  refine (hsum n).trans (ENNReal.ofReal_le_ofReal ?_)
  nlinarith [mul_le_mul_of_nonneg_left (sum_three_quarters_le n) (Real.sqrt_nonneg D)]

theorem AreaEndpointBoundStatement_holds :
    SFLean.Full.Defs.Paths.AreaEndpointBoundStatement := by
  intro hBorel hmid hid hinc hconv β R hR
  obtain ⟨D, hD, hbound⟩ := hinc hmid hid β R hR
  refine ⟨(2*R^2 + 4*Real.sqrt D)^2, sq_nonneg _, ?_⟩
  intro x y x₀ hx hy hx₀
  have hf (n : ℕ) : AEStronglyMeasurable (singleLeftSum n x₀) (singleBridge β x y) :=
    (continuous_singleLeftSum n x₀).measurable.aestronglyMeasurable
  have ha : AEStronglyMeasurable (singleArea x₀) (singleBridge β x y) :=
    (hBorel x₀).1.aestronglyMeasurable
  have hn : eLpNorm (singleArea x₀) 2 (singleBridge β x y) ≤
      ENNReal.ofReal (2*R^2 + 4*Real.sqrt D) := by
    apply Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (hf := hf) (hg := ha)
    · exact Eventually.of_forall fun n =>
        eLpNorm_le_of_increment_bounds (singleBridge β x y) (fun m => singleLeftSum m x₀)
          hf (2*R^2) D (by positivity) hD (initial_eLpNorm_bound β R hR x y x₀ hx hy hx₀)
          (hbound x y x₀ hx hy hx₀) n
    · exact (hconv hBorel hmid hid hinc β x y x₀).1
  refine ⟨hn.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  rw [← eLpNorm_two_sq (singleBridge β x y) (singleArea x₀) ha,
    ENNReal.ofReal_pow (by positivity)]
  exact pow_le_pow_left' hn 2

end SFLean.Full.W.PATH004
