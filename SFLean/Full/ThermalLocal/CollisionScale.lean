module

public import SFLean.Full.ThermalLocal.BridgeNodes
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! Scalar conversion of the mesh estimates into the powers printed in P:3388. -/
noncomputable section
open MeasureTheory Set
namespace SFLean.Full.ThermalLocal

theorem collision_normalization : CollisionNormalizationStatement := by
  intro p hp
  have hs : Real.sqrt (p.D⁻¹) = p.D^(-(1/2):ℝ) := by
    rw [Real.sqrt_eq_rpow, ←Real.rpow_neg_one, ←Real.rpow_mul hp.le]
    norm_num
  have hpower : (p.D^(1/4:ℝ)/p.D)/p.D^(-(1/2):ℝ) = p.D^(-(1/4):ℝ) := by
    calc
      _ = (p.D^(1/4:ℝ)/p.D^(1:ℝ))/p.D^(-(1/2):ℝ) := by rw [Real.rpow_one]
      _ = p.D^(((1/4:ℝ)-1)-(-(1/2):ℝ)) := by rw [←Real.rpow_sub hp, ←Real.rpow_sub hp]
      _ = _ := by norm_num
  unfold singleError radius
  rw [hs]
  calc
    _ = p.α*(p.t/p.D+(p.D^(1/4:ℝ)/p.D)/p.D^(-(1/2):ℝ)) := by ring
    _ = _ := by rw [hpower]

theorem collision_scale : CollisionScaleStatement := by
  intro Q₀ C hQ₀ hC
  let Q := 16*Q₀*(C+1)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  refine ⟨Q,hQ,?_⟩
  intro p hpC hD ht hr
  have hDp : 0 < p.D := zero_lt_one.trans_le hD
  have hi : 0 < p.D⁻¹ := inv_pos.mpr hDp
  have hs : 0 < Real.sqrt (p.D⁻¹) := Real.sqrt_pos.mpr hi
  have hs2 : 0 < Real.sqrt (p.D⁻¹/2) := Real.sqrt_pos.mpr (by positivity)
  have hroot : Real.sqrt (p.D⁻¹) ≤ 2*Real.sqrt (p.D⁻¹/2) := by
    nlinarith [Real.sq_sqrt hi.le, Real.sq_sqrt (show 0 ≤ p.D⁻¹/2 by positivity)]
  have hinv : 1/Real.sqrt (p.D⁻¹/2) ≤ 2/Real.sqrt (p.D⁻¹) := by
    apply (div_le_div_iff₀ hs2 hs).mpr
    simpa only [one_mul] using hroot
  have hR : 1 ≤ p.D^(1/12:ℝ) := Real.one_le_rpow hD (by norm_num)
  have hpower : (p.D^(1/12:ℝ))^3 = p.D^(1/4:ℝ) := by
    rw [←Real.rpow_natCast, ←Real.rpow_mul hDp.le]
    norm_num
  have hcube : (1+oscillationBound p)^3 ≤ 8*p.D^(1/4:ℝ) := by
    change (1+p.D^(1/12:ℝ))^3 ≤ _
    calc
      _ ≤ (2*p.D^(1/12:ℝ))^3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
      _ = _ := by rw [mul_pow,hpower]; norm_num
  let a := p.t*radius p
  let d := radius p*p.D^(1/4:ℝ)/Real.sqrt (p.D⁻¹)
  have ha : 0 ≤ a := mul_nonneg ht hr
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have htail : radius p*(1+oscillationBound p)^3/Real.sqrt (p.D⁻¹/2) ≤ 16*d := by
    calc
      _ ≤ radius p*(8*p.D^(1/4:ℝ))/Real.sqrt (p.D⁻¹/2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcube hr) hs2.le
      _ = (8*radius p*p.D^(1/4:ℝ))*(1/Real.sqrt (p.D⁻¹/2)) := by ring
      _ ≤ (8*radius p*p.D^(1/4:ℝ))*(2/Real.sqrt (p.D⁻¹)) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = _ := by dsimp [d]; ring
  have herror : meshError p ≤ C*a+16*d := by
    unfold meshError
    rw [hpC]
    dsimp [a]
    nlinarith
  have hQa : Q₀*C ≤ Q := by dsimp [Q]; nlinarith
  have hQd : 16*Q₀ ≤ Q := by dsimp [Q]; nlinarith
  calc
    _ ≤ Q₀*(C*a+16*d) := mul_le_mul_of_nonneg_left herror hQ₀.le
    _ = (Q₀*C)*a+(16*Q₀)*d := by ring
    _ ≤ Q*a+Q*d := add_le_add (mul_le_mul_of_nonneg_right hQa ha)
      (mul_le_mul_of_nonneg_right hQd hd)
    _ = _ := by dsimp [singleError,a,d]; ring

end SFLean.Full.ThermalLocal
