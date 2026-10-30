module

public import SFLean.Full.Area.SeriesLimitNodes
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

@[expose] public section

/-! Exact Wiener tail energy from finite mixed moments and convergence in L². -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ARW045
open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem integral_norm_sq_toLp {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure α} {f : α → E}
    (hf : MemLp f 2 μ) : (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖hf.toLp f‖ ^ 2 := by
  calc
    _ = ∫ x, inner ℝ (hf.toLp f x) (hf.toLp f x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [hx, real_inner_self_eq_norm_sq]
    _ = inner ℝ (hf.toLp f) (hf.toLp f) := (L2.inner_def _ _).symm
    _ = _ := real_inner_self_eq_norm_sq _

theorem tendsto_integral_norm_sq_sub {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure α}
    {u : ℕ → α → E} {f g : α → E} (hu : ∀ n, MemLp (u n) 2 μ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun n => eLpNorm (u n - f) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖u n x - g x‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ x, ‖f x - g x‖ ^ 2 ∂μ)) := by
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u hu f hf).2 h
  have hid (v : α → E) (hv : MemLp v 2 μ) :
      (∫ x, ‖v x - g x‖ ^ 2 ∂μ) = ‖hv.toLp v - hg.toLp g‖ ^ 2 := by
    rw [← MemLp.toLp_sub]
    exact integral_norm_sq_toLp (hv.sub hg)
  simpa only [← hid] using ((ht.sub_const (hg.toLp g)).norm.pow 2)

theorem finite_coordinate_tail (hf : WienerFiniteMomentsStatement) {m n : ℕ}
    (hmn : m ≤ n) (i : Fin 3) :
    (∫ w, (singleLeftSum n 0 w i - singleLeftSum m 0 w i)^2 ∂wiener3) =
      (1/4 : ℝ) * ((1/2 : ℝ)^m - (1/2 : ℝ)^n) := by
  have hn := hf.2 n n le_rfl i i
  have hm := hf.2 m m le_rfl i i
  have hc := hf.2 m n hmn i i
  have hsub : Integrable (fun w =>
      singleLeftSum n 0 w i * singleLeftSum n 0 w i -
      2 * (singleLeftSum m 0 w i * singleLeftSum n 0 w i)) wiener3 :=
    hn.1.sub (hc.1.const_mul 2)
  calc
    _ = ∫ w, singleLeftSum n 0 w i * singleLeftSum n 0 w i -
        2 * (singleLeftSum m 0 w i * singleLeftSum n 0 w i) +
        singleLeftSum m 0 w i * singleLeftSum m 0 w i ∂wiener3 := by
      apply integral_congr_ae
      exact ae_of_all _ (fun w => by ring)
    _ = _ := by
      rw [integral_add hsub hm.1, integral_sub hn.1 (hc.1.const_mul 2),
        integral_const_mul, hn.2, hm.2, hc.2]
      simp only [delta, ite_true, mul_one]
      ring

theorem finite_tail_energy (hf : WienerFiniteMomentsStatement) {m n : ℕ} (hmn : m ≤ n) :
    (∫ w, ‖singleLeftSum n 0 w - singleLeftSum m 0 w‖ ^ 2 ∂wiener3) =
      (3/4 : ℝ) * ((1/2 : ℝ)^m - (1/2 : ℝ)^n) := by
  have hmem := (hf.1 n).1.sub (hf.1 m).1
  calc
    _ = ∑ i : Fin 3,
        ∫ w, (singleLeftSum n 0 w i - singleLeftSum m 0 w i)^2 ∂wiener3 := by
      simp_rw [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply]
      exact integral_finsetSum Finset.univ (fun i _ => (hmem.eval_piLp i).integrable_sq)
    _ = ∑ _i : Fin 3, (1/4 : ℝ) * ((1/2 : ℝ)^m - (1/2 : ℝ)^n) := by
      exact Finset.sum_congr rfl (fun i _ => finite_coordinate_tail hf hmn i)
    _ = _ := by simp; ring

theorem WienerLimitTailEnergyStatement_holds :
    SFLean.Full.Area.WienerLimitTailEnergyStatement := by
  intro hconv hf m
  have hmem := hconv.2.1.sub (hf.1 m).1
  refine ⟨hmem.norm.integrable_sq, ?_⟩
  have ht := tendsto_integral_norm_sq_sub (fun n => (hf.1 n).1)
    hconv.2.1 (hf.1 m).1 hconv.2.2
  have hpow : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hv : Tendsto (fun n : ℕ => (3/4 : ℝ) * ((1/2 : ℝ)^m - (1/2 : ℝ)^n))
      atTop (𝓝 ((3/4 : ℝ) * (1/2 : ℝ)^m)) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hpow).const_mul (3/4 : ℝ)
  have he : (fun n => ∫ w, ‖singleLeftSum n 0 w - singleLeftSum m 0 w‖^2 ∂wiener3)
      =ᶠ[atTop] (fun n => (3/4 : ℝ) * ((1/2 : ℝ)^m - (1/2 : ℝ)^n)) := by
    filter_upwards [eventually_ge_atTop m] with n hn
    exact finite_tail_energy hf hn
  exact tendsto_nhds_unique ht (hv.congr' he.symm)

end SFLean.Full.W.ARW045
