module

public import SFLean.W.LTX030.Marginal

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

namespace SFLean.Full.W.LTX030

open SFLean.Full.Defs.Paths SFLean.Full.Torus
open OAI.HardSphere.GaussianPacking

theorem inverse_sqrt_cube {x : ℝ} (hx : 0 < x) :
    ((Real.sqrt x)⁻¹)^3 = 1/(x*Real.sqrt x) := by
  have hs := Real.sq_sqrt hx.le
  have hsp := Real.sqrt_pos.mpr hx
  field_simp
  nlinarith

theorem packing_factor_le {x b : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hb : b ≤ x⁻¹) :
    1+(Real.sqrt b)^3 ≤ 2/(x*Real.sqrt x) := by
  have hs : Real.sqrt x ≤ 1 := by simpa using Real.sqrt_le_sqrt hx1
  have hd : 0 < x*Real.sqrt x := mul_pos hx (Real.sqrt_pos.mpr hx)
  have hd1 : x*Real.sqrt x ≤ 1 := by
    calc
      _ ≤ x*1 := mul_le_mul_of_nonneg_left hs hx.le
      _ ≤ 1 := by simpa using hx1
  have h1 : 1 ≤ 1/(x*Real.sqrt x) := (le_div_iff₀ hd).2 (by simpa using hd1)
  have hs' : Real.sqrt b ≤ (Real.sqrt x)⁻¹ := by
    simpa only [Real.sqrt_inv] using Real.sqrt_le_sqrt hb
  have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg b) hs' 3
  rw [inverse_sqrt_cube hx] at h3
  calc
    _ ≤ 1/(x*Real.sqrt x)+1/(x*Real.sqrt x) := add_le_add h1 h3
    _ = _ := by ring

theorem three_halves {x : ℝ} (hx : 0 < x) : x^(3/2 : ℝ) = x*Real.sqrt x := by
  rw [show (3/2 : ℝ) = 1+1/2 by norm_num, Real.rpow_add hx,
    Real.rpow_one, ← Real.sqrt_eq_rpow]

theorem collision_radius_cube (p : SlabParams) (hs : standing p) :
    (r p*(1+2*D p^(1/12 : ℝ)))^3 ≤ 27*r p^3*D p^(1/4 : ℝ) := by
  have hD : 1 ≤ D p := by linarith [hs.2.2.2.1]
  have hA : 1 ≤ D p^(1/12 : ℝ) := Real.one_le_rpow hD (by norm_num)
  have he : (D p^(1/12 : ℝ))^3 = D p^(1/4 : ℝ) := by
    rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ D p)]
    norm_num
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 1+2*D p^(1/12 : ℝ))
    (by linarith : 1+2*D p^(1/12 : ℝ) ≤ 3*D p^(1/12 : ℝ)) 3
  rw [mul_pow, he] at hh
  have hr := radius_pos p hs
  have h := mul_le_mul_of_nonneg_left hh (pow_nonneg hr.le 3)
  convert h using 1 <;> ring

theorem interval_start_scales (p : SlabParams) (hs : standing p)
    (q : ℕ) (hq : q < Torus.mt p)
    (hstart : (D p)⁻¹/2 ≤ (q : ℝ)*p.t.val/Torus.mt p) :
    0 < (intervalStart p q hq).val ∧ (intervalStart p q hq).val ≤ 1/2 ∧
      0 < (q : ℝ)*p.t.val/Torus.mt p ∧ (q : ℝ)*p.t.val/Torus.mt p ≤ 1 ∧
      (q : ℝ)*p.t.val/Torus.mt p ≤
        2*(OAI.HardSphere.Bridge.legVariance (slabDuration p).val (intervalStart p q hq) : ℝ) := by
  have hn : (0 : ℝ) < Torus.mt p := by exact_mod_cast mesh_count_pos p hs
  have hD : 0 < D p := by linarith [hs.2.2.2.1]
  have ht := p.t.property
  have hphys : 0 < (q : ℝ)*p.t.val/Torus.mt p :=
    (by positivity : 0 < (D p)⁻¹/2).trans_le hstart
  have hqpos : 0 < (q : ℝ) := by
    have hp := (div_pos_iff_of_pos_right hn).1 hphys
    exact (mul_pos_iff_of_pos_right ht).1 hp
  have hu : 0 < (intervalStart p q hq).val := by dsimp [intervalStart]; positivity
  have hu1 : (intervalStart p q hq).val ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*(Torus.mt p : ℝ))).2
    have hq' : (q : ℝ) < Torus.mt p := by exact_mod_cast hq
    change (q : ℝ) ≤ _
    linarith
  have he : (slabDuration p).val*(intervalStart p q hq).val =
      (q : ℝ)*p.t.val/Torus.mt p := by dsimp [slabDuration, intervalStart]; ring
  have hphys1 : (q : ℝ)*p.t.val/Torus.mt p ≤ 1 := by
    rw [← he]
    change 2*p.t.val*(intervalStart p q hq).val ≤ 1
    nlinarith [hs.2.2.2.2.2.1]
  refine ⟨hu, hu1, hphys, hphys1, ?_⟩
  rw [OAI.HardSphere.Bridge.legVariance_val (slabDuration p).property.le]
  have hm := mul_le_mul_of_nonneg_left
    (by linarith : 1 ≤ 2*(1-(intervalStart p q hq).val)) hphys.le
  rw [← he] at hm ⊢
  nlinarith

theorem interval_collision_bound : intervalCollisionBound (864*packingConstant^2) := by
  intro p hs E _ _ i _ j _ k _ _ l _ _ η hη q hq hstart
  obtain ⟨hu, hu1, hphys, hphys1, hv⟩ := interval_start_scales p hs q hq hstart
  let u := intervalStart p q hq
  let a : ℝ := (q : ℝ)*p.t.val/Torus.mt p
  let R := r p*(1+2*D p^(1/12 : ℝ))
  have ht := p.t.property
  have ht1 := hs.2.2.2.2.2.1
  have hpc := packingConstant_pos
  have hD : 0 < D p := by linarith [hs.2.2.2.1]
  have hR : 0 ≤ R := by dsimp [R]; have hr := radius_pos p hs; positivity
  have hL : 1 ≤ (side p).val := by
    change (1 : ℝ) ≤ p.K.val
    have hk := hs.2.2.1
    exact_mod_cast (by omega : 1 ≤ p.K.val)
  have hbound := (measure_mono (μ := singleBridge p E i j)
    (collision_subset_positionBall p hs E i j k l η hη q hq)).trans
      (singleBridge_position_ball p hL E i j u hu (by linarith) (η u) R hR)
  have htden : 0 < p.t.val*Real.sqrt p.t.val := mul_pos ht (Real.sqrt_pos.mpr ht)
  have haden : 0 < a*Real.sqrt a := mul_pos hphys (Real.sqrt_pos.mpr hphys)
  have hB₁ := packing_factor_le ht ht1
    (inv_anti₀ ht (show p.t.val ≤ 4*(slabDuration p).val by
      change p.t.val ≤ 4*(2*p.t.val); linarith))
  have hB₂ := packing_factor_le hphys hphys1 (inv_anti₀ hphys hv)
  have hA : packingConstant*(1+(Real.sqrt ((4*(slabDuration p).val)⁻¹))^3) ≤
      2*packingConstant/(p.t.val*Real.sqrt p.t.val) := by
    convert mul_le_mul_of_nonneg_left hB₁ hpc.le using 1
    ring
  have hB : packingConstant*
      (1+(Real.sqrt ((2*(OAI.HardSphere.Bridge.legVariance (slabDuration p).val u : ℝ))⁻¹))^3)*(2*R)^3 ≤
      2*packingConstant*(2*R)^3/(a*Real.sqrt a) := by
    convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB₂ hpc.le)
      (pow_nonneg (by linarith : 0 ≤ 2*R) 3) using 1
    ring
  have hA0 : 0 ≤ packingConstant*(1+(Real.sqrt ((4*(slabDuration p).val)⁻¹))^3) := by positivity
  rw [← ENNReal.ofReal_mul hA0] at hbound
  apply hbound.trans
  apply ENNReal.ofReal_le_ofReal
  apply (mul_le_mul hA hB (by positivity) (by positivity)).trans
  have hr := radius_pos p hs
  have hc := mul_le_mul_of_nonneg_left (collision_radius_cube p hs)
    (show 0 ≤ 32*packingConstant^2 by positivity)
  rw [three_halves ht, three_halves hphys]
  calc
    _ = 32*packingConstant^2*R^3/
        ((p.t.val*Real.sqrt p.t.val)*(a*Real.sqrt a)) := by ring
    _ ≤ 864*packingConstant^2*r p^3*D p^(1/4 : ℝ)/
        ((p.t.val*Real.sqrt p.t.val)*(a*Real.sqrt a)) := by
      apply (div_le_div_iff_of_pos_right (mul_pos htden haden)).2
      convert hc using 1
      ring

theorem IntervalCollisionStatement_holds : SFLean.Full.Torus.IntervalCollisionStatement := by
  intro _ _ _ _ _
  have hpc := packingConstant_pos
  exact ⟨864*packingConstant^2, by positivity, interval_collision_bound⟩

end SFLean.Full.W.LTX030
