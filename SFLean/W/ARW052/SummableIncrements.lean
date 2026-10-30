module

public import SFLean.Full.Area.SeriesNodes
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal Topology

namespace SFLean.Full.W.ARW052

theorem eLpNorm_two_eq_sqrt_integral {Ω E : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {f : Ω → E} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ)) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow, one_div]
    using MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) hf

theorem summable_norm_ae_of_geometric_energy {Ω E : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {f : ℕ → Ω → E} {c q : ℝ}
    (hc : 0 ≤ c) (hq : 0 ≤ q) (hq_one : q < 1)
    (hf : ∀ m, MemLp (f m) 2 μ)
    (henergy : ∀ m, (∫ x, ‖f m x‖ ^ 2 ∂μ) = c * q ^ m) :
    ∀ᵐ x ∂μ, Summable (fun m => ‖f m x‖) := by
  have hsqrt_pow (m : ℕ) : Real.sqrt (q ^ m) = Real.sqrt q ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hq m), ih, pow_succ]
  have hsqrt_lt : Real.sqrt q < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hq hq_one
  have hsum : Summable (fun m : ℕ => Real.sqrt c * Real.sqrt q ^ m) :=
    (summable_geometric_of_lt_one (Real.sqrt_nonneg q) hsqrt_lt).mul_left _
  have hnorm (m : ℕ) : eLpNorm (f m) 2 μ =
      ENNReal.ofReal (Real.sqrt c * Real.sqrt q ^ m) := by
    rw [eLpNorm_two_eq_sqrt_integral (hf m), henergy m, Real.sqrt_mul hc, hsqrt_pow]
  apply summable_norm_of_tsum_eLpNorm_ne_top (p := 2) (by norm_num)
  simpa only [hnorm] using hsum.tsum_ofReal_ne_top

theorem SummableIncrementNormsStatement_holds :
    SFLean.Full.Area.SummableIncrementNormsStatement := by
  intro h
  exact summable_norm_ae_of_geometric_energy
    (c := 3 / 8) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (fun m => (h m).1) (fun m => (h m).2)

end SFLean.Full.W.ARW052
