module

public import SFLean.W.AFD37.StateBounds

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD37
open Thermal.Energy Thermal.Spatial

def registerConstant : ℝ := -Real.log (1-Real.exp (-1))

def shellE (C Cmask : ℝ) : ℝ := 2*C*Cmask + |registerConstant| + 1

theorem shellE_pos (C Cmask : ℝ) (hC : 0 < C) (hm : 0 < Cmask) :
    0 < shellE C Cmask := by
  unfold shellE
  positivity

theorem zeroMode_le_one (g : Geometry) (hg : geometryValid g) : zeroMode g ≤ 1 := by
  cases g with
  | container U => norm_num [zeroMode]
  | torus L =>
    obtain ⟨K, hK, hL⟩ := hg.1
    have hL1 : 1 ≤ L.val := by rw [hL]; exact_mod_cast (show 1 ≤ K by omega)
    change (L.val^3)⁻¹ ≤ 1
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hL1)

theorem shell_shape_ge_one (A : Finset Site) (hA : A.Nonempty) (h : ℝ) (hh : 0 ≤ h) :
    1 ≤ (h+4)^3*(A.card : ℝ) := by
  have hc : (1 : ℝ) ≤ A.card := by exact_mod_cast Finset.one_le_card.mpr hA
  have hs : (1 : ℝ) ≤ (h+4)^3 := one_le_pow₀ (by linarith : (1 : ℝ) ≤ h+4)
  nlinarith

theorem shell_entropy_error (p : Parameters) (b C Cmask : ℝ)
    (hp : spatialRegime p b) (hC : 0 < C) (hm : 0 < Cmask)
    (A : Finset Site) (hA : A.Nonempty) (h : ℝ) (hh : 0 ≤ h)
    (O : Set Point) (hv : regionSize p.geometry O ≤ Cmask*(h+4)^3*(A.card : ℝ)) :
    C*p.T*regionSize p.geometry O * (zeroMode p.geometry + Real.rpow p.T (3/2 : ℝ)) +
      p.T*registerConstant ≤ shellE C Cmask*p.alpha*(h+4)^3*(A.card : ℝ) := by
  let S := (h+4)^3*(A.card : ℝ)
  have hS : 1 ≤ S := shell_shape_ge_one A hA h hh
  have hS0 : 0 ≤ S := by linarith
  have hT : 0 ≤ p.T := hp.1.2.2.2.1.le
  have hT1 : p.T ≤ 1 := hp.2.2.2.1
  have hz := zeroMode_le_one p.geometry hp.1.1
  have ht : Real.rpow p.T (3/2 : ℝ) ≤ 1 :=
    Real.rpow_le_one hT hT1 (by norm_num)
  have hpow0 : 0 ≤ Real.rpow p.T (3/2 : ℝ) := Real.rpow_nonneg hT _
  have hregion : 0 ≤ regionSize p.geometry O := ENNReal.toReal_nonneg
  have hvol : regionSize p.geometry O ≤ Cmask*S := by
    simpa only [S, mul_assoc] using hv
  have hcoeff : C*p.T ≤ C := by nlinarith only [hC, hT1]
  have herror : C*p.T*regionSize p.geometry O *
      (zeroMode p.geometry + Real.rpow p.T (3/2 : ℝ)) ≤ 2*C*Cmask*S := by
    calc
      _ ≤ C*p.T*regionSize p.geometry O * 2 := by
        gcongr
        linarith only [hz, ht]
      _ ≤ C*regionSize p.geometry O * 2 := by gcongr
      _ ≤ C*(Cmask*S)*2 := by gcongr
      _ = _ := by ring
  have hreg : p.T*registerConstant ≤ |registerConstant| * S := by
    calc
      _ ≤ p.T*|registerConstant| := mul_le_mul_of_nonneg_left (le_abs_self _) hT
      _ ≤ |registerConstant| := mul_le_of_le_one_left (abs_nonneg _) hT1
      _ ≤ |registerConstant| * S := le_mul_of_one_le_right (abs_nonneg _) hS
  have hE0 : 0 ≤ shellE C Cmask := (shellE_pos C Cmask hC hm).le
  have hα := mul_le_mul_of_nonneg_right hp.2.1 hE0
  have hαS := mul_le_mul_of_nonneg_right hα hS0
  rw [mul_assoc (shellE C Cmask*p.alpha)]
  change _ ≤ shellE C Cmask*p.alpha*S
  calc
    _ ≤ 2*C*Cmask*S + |registerConstant| * S := add_le_add herror hreg
    _ ≤ shellE C Cmask*S := by
      dsimp only [shellE]
      nlinarith only [hS0]
    _ ≤ shellE C Cmask*p.alpha*S := by nlinarith only [hαS]

end SFLean.Full.W.AFD37
