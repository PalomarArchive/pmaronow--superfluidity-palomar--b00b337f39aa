module

public import SFLean.Full.Contrib.ACAL.Energy
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ACAL18

open SFLean.Full.Thermal.Energy

theorem zeroMode_nonneg (g : Geometry) : 0 ≤ zeroMode g := by
  cases g with
  | torus L => exact inv_nonneg.mpr (pow_nonneg L.property.le 3)
  | container U => exact le_rfl

theorem regionSize_nonneg (g : Geometry) (O : Set Point) : 0 ≤ regionSize g O :=
  ENNReal.toReal_nonneg

theorem heat_scale_rpow_le (T : ℝ) (hT : 0 < T) (m : ℕ) :
    Real.rpow ((T / (m + 1 : ℝ))⁻¹) (-3 / 2 : ℝ) ≤ Real.rpow T (3/2 : ℝ) := by
  have hn : (1 : ℝ) ≤ (m + 1 : ℝ) := by norm_num
  have hp : (0 : ℝ) < (m + 1 : ℝ) := lt_of_lt_of_le zero_lt_one hn
  have hd : 0 ≤ T / (m + 1 : ℝ) := (div_pos hT hp).le
  have hle : T / (m + 1 : ℝ) ≤ T := div_le_self hT.le hn
  simp only [Real.rpow_eq_pow]
  rw [show (-3 / 2 : ℝ) = -(3/2 : ℝ) by norm_num,
    Real.rpow_neg_eq_inv_rpow, inv_inv]
  exact Real.rpow_le_rpow hd hle (by norm_num)

theorem fugacity_coefficient_le (m : ℕ) :
    Real.exp (-(m + 1 : ℝ)) / (m + 1 : ℝ) ≤ Real.exp (-1 : ℝ) ^ m := by
  have hn : (1 : ℝ) ≤ (m + 1 : ℝ) := by norm_num
  calc
    Real.exp (-(m + 1 : ℝ)) / (m + 1 : ℝ) ≤ Real.exp (-(m + 1 : ℝ)) :=
      div_le_self (Real.exp_pos _).le hn
    _ ≤ Real.exp ((m : ℝ) * (-1)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := Real.exp_nat_mul _ _

/-- The geometric majorant also establishes finiteness before real conversion. -/
theorem idealGrandTrace_of_oneParticleHeat (a C : ℝ) (hC : 0 < C)
    (hheat : OneParticleHeatStatement a C) :
    IdealGrandTraceStatement a (C * (1 - Real.exp (-1 : ℝ))⁻¹) := by
  intro ha g hg O hO hfinite T hT
  have hq : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hqnorm : ‖Real.exp (-1 : ℝ)‖ < 1 := by
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hq
  have hgeom : Summable (fun m : ℕ => Real.exp (-1 : ℝ) ^ m) :=
    summable_geometric_of_norm_lt_one hqnorm
  let B := C * regionSize g O * (zeroMode g + Real.rpow T (3/2 : ℝ))
  have hB : 0 ≤ B := mul_nonneg
    (mul_nonneg hC.le (regionSize_nonneg g O))
    (add_nonneg (zeroMode_nonneg g) (Real.rpow_nonneg hT.le _))
  have htrace (m : ℕ) : idealHeatSum g O a (T / (m + 1 : ℝ)) ≤ ENNReal.ofReal B := by
    have hm : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have htime : 0 < T / (m + 1 : ℝ) := div_pos hT hm
    have hbound := hheat ha g hg O hO hfinite (T / (m + 1 : ℝ))⁻¹
      (inv_pos.mpr htime)
    have hbound' : idealHeatSum g O a (T / (m + 1 : ℝ)) ≤
        ENNReal.ofReal (C * regionSize g O *
          (zeroMode g + Real.rpow ((T / (m + 1 : ℝ))⁻¹) (-3/2 : ℝ))) := by
      simpa only [idealHeatSum, inv_inv] using hbound
    refine hbound'.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (heat_scale_rpow_le T hT m))
      (mul_nonneg hC.le (regionSize_nonneg g O))
  have htrace_finite (m : ℕ) : idealHeatSum g O a (T / (m + 1 : ℝ)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (htrace m)
  have htrace_real (m : ℕ) : (idealHeatSum g O a (T / (m + 1 : ℝ))).toReal ≤ B := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (htrace m)
    simpa only [ENNReal.toReal_ofReal hB] using h
  have hterm_nonneg (m : ℕ) : 0 ≤ idealGrandTerm g O a T m := by
    unfold idealGrandTerm
    positivity
  have hterm_bound (m : ℕ) : idealGrandTerm g O a T m ≤ Real.exp (-1 : ℝ) ^ m * B := by
    exact mul_le_mul (fugacity_coefficient_le m) (htrace_real m)
      ENNReal.toReal_nonneg (pow_nonneg (Real.exp_pos _).le m)
  have hmajorant : Summable (fun m : ℕ => Real.exp (-1 : ℝ) ^ m * B) :=
    hgeom.mul_right B
  have hsum : Summable (idealGrandTerm g O a T) :=
    hmajorant.of_nonneg_of_le hterm_nonneg hterm_bound
  refine ⟨htrace_finite, hsum, ?_⟩
  calc
    (∑' m, idealGrandTerm g O a T m) ≤ ∑' m : ℕ, Real.exp (-1 : ℝ) ^ m * B :=
      hsum.tsum_le_tsum hterm_bound hmajorant
    _ = (1 - Real.exp (-1 : ℝ))⁻¹ * B := by
      rw [tsum_mul_right, tsum_geometric_of_norm_lt_one hqnorm]
    _ = _ := by dsimp [B]; ring

theorem IdealGrandStatement_holds : SFLean.Full.Contrib.ACAL.IdealGrandStatement := by
  intro hheat a ha
  obtain ⟨C, hC, hheatC⟩ := hheat a ha
  refine ⟨C * (1 - Real.exp (-1 : ℝ))⁻¹, ?_,
    idealGrandTrace_of_oneParticleHeat a C hC hheatC⟩
  exact mul_pos hC (inv_pos.mpr (sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (by norm_num))))

end SFLean.Full.W.ACAL18
