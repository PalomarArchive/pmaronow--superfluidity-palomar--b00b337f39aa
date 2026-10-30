module

public import SFLean.W.AMM13.Estimates

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.AMM13
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab SFLean.Full.Contrib.AMM13

theorem RareKernelSelectionStatement_of_halfBridge
    (hbridge : HalfBridgeDominationStatement) :
    SFLean.Full.Contrib.AMM.RareKernelSelectionStatement := by
  intro hg s hf _ _
  obtain ⟨H, Cg, cg, hH, hCg, hcg, Cr, D0, hCr, h⟩ :=
    rare_kernel_estimates hbridge hg s hf
  refine ⟨1+2*H+2*H*Cg, cg, by positivity, hcg, Cr, D0, fun t _ => hCr t, ?_⟩
  intro k hk hC hc hkirr hfloor j hj
  obtain ⟨hq, ha, hs, hd, hA, hlat, hlam⟩ := hj
  have ht : 0 < j.q.t := hq.2.2.2.2.2.2.1
  have hD : 0 < density j.q := by linarith [hq.2.2.2.1]
  have hC0 : 0 < k.C := hk.1
  have hCr' : 0 < Cr j.q.t := hCr j.q.t
  have hkirr' : Cr j.q.t ≤ k.Cirregular j.q.t := hkirr j.q.t ht
  have htwo : 2*H ≤ k.C := by nlinarith [mul_pos hH hCg]
  have hone : 1 ≤ k.C := by nlinarith [mul_pos hH hCg]
  have hCg' : 2*H*Cg ≤ k.C^2 := by nlinarith [sq_nonneg (k.C-1)]
  apply (h j hq ha hs ((hfloor j.q.t ht).trans hd)).trans
  apply ENNReal.ofReal_le_ofReal
  cases he : j.E with
  | all =>
    simp only [he, epsilon, mul_one]
    exact mul_le_mul_of_nonneg_right htwo (by positivity)
  | diameter =>
    simp only [he, epsilon]
    have hexp : Real.exp (-cg/j.q.t) ≤ Real.exp (-k.c/j.q.t) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hc) ht.le)
    calc
      _ = (2*H*Cg)*j.q.t^(-3/2 : ℝ)*Real.exp (-cg/j.q.t) := by ring
      _ ≤ (k.C^2)*j.q.t^(-3/2 : ℝ)*Real.exp (-k.c/j.q.t) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hCg' (by positivity)) hexp
          (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  | irregular =>
    simp only [he, epsilon]
    have hcoef : (2*H)*Cr j.q.t ≤ k.C*k.Cirregular j.q.t :=
      mul_le_mul htwo hkirr' hCr'.le hC0.le
    calc
      _ = ((2*H)*Cr j.q.t)*(j.q.t^(-3/2 : ℝ)*density j.q^(-12 : ℝ)) := by ring
      _ ≤ (k.C*k.Cirregular j.q.t)*(j.q.t^(-3/2 : ℝ)*density j.q^(-12 : ℝ)) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = _ := by ring

end SFLean.Full.W.AMM13
