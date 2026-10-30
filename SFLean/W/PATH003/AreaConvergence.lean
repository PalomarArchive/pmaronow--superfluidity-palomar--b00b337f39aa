module

public import SFLean.Full.Defs.Paths.AreaNodes
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Dyadic area convergence from the geometric bound on squared increments. -/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.PATH003

open SFLean.Full.Defs.Paths

lemma continuous_singleLeftSum (m : ℕ) (x₀ : R3) : Continuous (singleLeftSum m x₀) := by
  unfold singleLeftSum cross3
  fun_prop

lemma eLpNorm_two_le_of_lintegral_sq_le
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} (hf : AEStronglyMeasurable f μ) {b : ℝ≥0∞}
    (hb : (∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂μ) ≤ b) :
    eLpNorm f 2 μ ≤ b ^ (1/2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf]
  have he (z : α) : ‖f z‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖f z‖ ^ 2) := by
    rw [ENNReal.rpow_two, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  norm_num only [ENNReal.toReal_ofNat]
  simp_rw [he]
  exact ENNReal.rpow_le_rpow hb (by norm_num)

/-- Taking square roots of a geometric second-moment estimate gives summable L2 norms. -/
lemma tsum_eLpNorm_ne_top_of_geometric_sq
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (f : ℕ → α → E) (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n, (∫⁻ z, ENNReal.ofReal (‖f n z‖ ^ 2) ∂μ) ≤
      ENNReal.ofReal (C * (1/2 : ℝ)^n)) :
    (∑' n, eLpNorm (f n) 2 μ) ≠ ∞ := by
  let q : ℝ≥0∞ := ENNReal.ofReal (1/2 : ℝ) ^ (1/2 : ℝ)
  have hq : q < 1 := ENNReal.rpow_lt_one (by norm_num) (by norm_num)
  have hnorm (n : ℕ) : eLpNorm (f n) 2 μ ≤ ENNReal.ofReal C ^ (1/2 : ℝ) * q^n := by
    refine (eLpNorm_two_le_of_lintegral_sq_le (hf n) (hb n)).trans_eq ?_
    rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_pow (by norm_num),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    congr 1
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_comm,
      ENNReal.rpow_mul_natCast]
  apply ne_of_lt
  refine (ENNReal.tsum_le_tsum hnorm).trans_lt ?_
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
    (tsum_geometric_lt_top.mpr hq)

/-- Sum the increments in L2 and almost everywhere, then telescope the finite sums. -/
lemma convergence_of_summable_increments
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [CompleteSpace E]
    {μ : Measure α} (f : ℕ → α → E)
    (hf : ∀ n, MemLp (fun z => f (n+1) z - f n z) 2 μ)
    (hs : (∑' n, eLpNorm (fun z => f (n+1) z - f n z) 2 μ) ≠ ∞) :
    ∃ g : α → E,
      (∀ᵐ z ∂μ, Tendsto (fun n => f n z) atTop (𝓝 (g z))) ∧
      Tendsto (fun n => eLpNorm (fun z => f n z - g z) 2 μ) atTop (𝓝 0) := by
  let u : ℕ → Lp E 2 μ := fun n => (hf n).toLp (fun z => f (n+1) z - f n z)
  let s : Lp E 2 μ := ∑' n, u n
  have hu : (∑' n, ‖u n‖ₑ) ≠ ∞ := by
    simpa only [u, Lp.enorm_toLp] using hs
  have hu_sum : Summable u := Summable.of_enorm hu
  have hu_ae : ∀ᵐ z ∂μ, ∀ n, u n z = f (n+1) z - f n z :=
    ae_all_iff.mpr (fun n => (hf n).coeFn_toLp)
  have hlim : ∀ᵐ z ∂μ,
      Tendsto (fun n => f n z - f 0 z) atTop (𝓝 (s z)) := by
    filter_upwards [Lp.hasSum_coeFn_tsum hu, hu_ae] with z hz he
    have ht := hz.tendsto_sum_nat
    simpa only [he, Finset.sum_range_sub (fun n => f n z)] using ht
  refine ⟨fun z => s z + f 0 z, ?_, ?_⟩
  · filter_upwards [hlim] with z hz
    simpa only [sub_add_cancel] using hz.add_const (f 0 z)
  · have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'
      (fun n => ∑ i ∈ Finset.range n, u i) s).mp hu_sum.tendsto_sum_tsum_nat
    apply ht.congr' (Eventually.of_forall (fun n => ?_))
    apply eLpNorm_congr_ae
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range n) u, hu_ae] with z hz he
    simp only [Pi.sub_apply, hz, he, Finset.sum_range_sub (fun n => f n z)]
    abel

lemma singleArea_eq_of_tendsto (x₀ : R3) (z : C(Time, R3)) {v : R3}
    (hv : Tendsto (fun m => singleLeftSum m x₀ z) atTop (𝓝 v)) :
    singleArea x₀ z = v := by
  have hex : ∃ w, Tendsto (fun m => singleLeftSum m x₀ z) atTop (𝓝 w) := ⟨v, hv⟩
  unfold singleArea
  rw [ite_eq_left hex]
  exact tendsto_nhds_unique (Classical.epsilon_spec hex) hv

theorem AreaConvergenceStatement_holds : SFLean.Full.Defs.Paths.AreaConvergenceStatement := by
  intro _hBorel hMidpoint hIdentity hIncrement β x y x₀
  let R : ℝ := ‖x‖ + ‖y‖ + ‖x₀‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hx : ‖x‖ ≤ R := by dsimp [R]; linarith [norm_nonneg y, norm_nonneg x₀]
  have hy : ‖y‖ ≤ R := by dsimp [R]; linarith [norm_nonneg x, norm_nonneg x₀]
  have hx₀ : ‖x₀‖ ≤ R := by dsimp [R]; linarith [norm_nonneg x, norm_nonneg y]
  obtain ⟨C, hC, hbound⟩ := hIncrement hMidpoint hIdentity β R hR
  let f : ℕ → C(Time, R3) → R3 := fun m => singleLeftSum m x₀
  have hmeas (m : ℕ) : AEStronglyMeasurable (fun z => f (m+1) z - f m z)
      (singleBridge β x y) :=
    ((continuous_singleLeftSum (m+1) x₀).sub
      (continuous_singleLeftSum m x₀)).aestronglyMeasurable
  have hs : (∑' m, eLpNorm (fun z => f (m+1) z - f m z) 2 (singleBridge β x y)) ≠ ∞ :=
    tsum_eLpNorm_ne_top_of_geometric_sq (fun m z => f (m+1) z - f m z)
      hmeas hC (hbound x y x₀ hx hy hx₀)
  have hmem (m : ℕ) : MemLp (fun z => f (m+1) z - f m z) 2 (singleBridge β x y) :=
    (ENNReal.le_tsum m).trans_lt hs.lt_top
  obtain ⟨g, hg, hL2⟩ := convergence_of_summable_increments f hmem hs
  have heq : g =ᵐ[singleBridge β x y] singleArea x₀ := by
    filter_upwards [hg] with z hz
    exact (singleArea_eq_of_tendsto x₀ z hz).symm
  constructor
  · filter_upwards [hg, heq] with z hz he
    exact he ▸ hz
  · exact hL2.congr' (Eventually.of_forall (fun m =>
      eLpNorm_congr_ae (EventuallyEq.rfl.sub heq)))

end SFLean.Full.W.PATH003
