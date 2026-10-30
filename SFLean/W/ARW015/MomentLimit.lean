module

public import SFLean.Full.Area.MomentNodes
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.ARW015

open SFLean.Full.Defs.Paths SFLean.Full.Area

lemma inner_toLp_eq_integral_mul
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp only [hx, hy, Real.inner_apply]

lemma tendsto_integral_mul_of_L2
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : ℕ → α → ℝ} {F G : α → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : ∀ n, MemLp (g n) 2 μ)
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ)
    (hf_lim : Tendsto (fun n => eLpNorm (f n - F) 2 μ) atTop (𝓝 0))
    (hg_lim : Tendsto (fun n => eLpNorm (g n - G) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x * g n x ∂μ) atTop (𝓝 (∫ x, F x * G x ∂μ)) := by
  have htf := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf F hF).mpr hf_lim
  have htg := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hg G hG).mpr hg_lim
  simpa only [inner_toLp_eq_integral_mul] using htf.inner (𝕜 := ℝ) htg

lemma tendsto_coordinate_eLpNorm
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → R3} {F : α → R3}
    (hf : ∀ n, MemLp (f n) 2 μ) (hF : MemLp F 2 μ)
    (hlim : Tendsto (fun n => eLpNorm (f n - F) 2 μ) atTop (𝓝 0))
    (i : Fin 3) :
    Tendsto (fun n => eLpNorm (fun x => f n x i - F x i) 2 μ) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) (fun n => ?_)
  exact eLpNorm_mono ((hf n).eval_piLp i |>.sub (hF.eval_piLp i)).aestronglyMeasurable
    (fun x => PiLp.norm_apply_le (f n x - F x) i)

theorem BridgeMomentLimitStatement_holds : SFLean.Full.Area.BridgeMomentLimitStatement := by
  intro hBorel hMidpoint hIdentity hBound hConv hChord hIncrement hOrthogonal hFinite t X d
  have hfin := hFinite hMidpoint hIdentity hChord hIncrement hOrthogonal t X d
  have hlim := (hConv hBorel hMidpoint hIdentity hBound t X (X+d) X).2
  have hmem : MemLp (singleArea X) 2 (singleBridge t X (X+d)) :=
    Lp.memLp_of_cauchy_tendsto (by norm_num) (fun n => (hfin n).1) (singleArea X) hlim
  have hprob : IsProbabilityMeasure (singleBridge t X (X+d)) := by
    unfold singleBridge normalizedEuclideanBridge independentNoise noiseLaw
    infer_instance
  let := hprob
  have hcoord (i : Fin 3) := tendsto_coordinate_eLpNorm (fun n => (hfin n).1) hmem hlim i
  refine ⟨hmem, ?_, ?_⟩
  · have hconst : MemLp (fun _ : Path => (1 : ℝ)) 2 (singleBridge t X (X+d)) :=
      memLp_const 1
    have hzero : Tendsto (fun _ : ℕ =>
        eLpNorm ((fun _ : Path => (1 : ℝ)) - (fun _ => 1)) 2 (singleBridge t X (X+d)))
        atTop (𝓝 0) := by simp
    ext i
    rw [eval_integral_piLp (fun j => (hmem.eval_piLp j).integrable (by norm_num)) i]
    have hmean := tendsto_integral_mul_of_L2
      (fun n => (hfin n).1.eval_piLp i) (fun _ => hconst)
      (hmem.eval_piLp i) hconst (hcoord i) hzero
    simp only [mul_one] at hmean
    have hmean_fin (n : ℕ) :
        (∫ x, singleLeftSum n X x i ∂singleBridge t X (X+d)) = 0 := by
      rw [← eval_integral_piLp
        (fun j => ((hfin n).1.eval_piLp j).integrable (by norm_num)) i, (hfin n).2.1]
      rfl
    simpa only [PiLp.zero_apply] using
      (tendsto_nhds_unique hmean (by simpa only [hmean_fin] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))))
  · intro i j
    refine ⟨(hmem.eval_piLp i).integrable_mul (hmem.eval_piLp j), ?_⟩
    have hprod := tendsto_integral_mul_of_L2
      (fun n => (hfin n).1.eval_piLp i) (fun n => (hfin n).1.eval_piLp j)
      (hmem.eval_piLp i) (hmem.eval_piLp j) (hcoord i) (hcoord j)
    have hhalf : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hquarter : Tendsto (fun n : ℕ => (1/4 : ℝ)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hformula : Tendsto
        (fun n : ℕ => t.val^2*((1/3 : ℝ)-(1/2 : ℝ)^n+(2/3 : ℝ)*(1/4 : ℝ)^n)*delta i j +
          (t.val/6)*(1-(1/4 : ℝ)^n)*(‖d‖^2*delta i j-d i*d j))
        atTop (𝓝 (bridgeCovariance t d i j)) := by
      convert ((tendsto_const_nhds.mul
        ((tendsto_const_nhds.sub hhalf).add (tendsto_const_nhds.mul hquarter))).mul
        tendsto_const_nhds).add
        ((tendsto_const_nhds.mul (tendsto_const_nhds.sub hquarter)).mul
          tendsto_const_nhds) using 1
      simp [bridgeCovariance, div_eq_mul_inv]
    exact tendsto_nhds_unique hprod
      (hformula.congr (fun n => ((hfin n).2.2 i j).symm))

end SFLean.Full.W.ARW015
