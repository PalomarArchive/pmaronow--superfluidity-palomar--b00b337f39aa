module

public import SFLean.Full.Contrib.CC01.Model.Parameters

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal Classical
namespace SFLean.Full.Contrib.CC01.Model
open SFLean.Full.NCRI

theorem coefficients_nonnegative (d : Context) (hd : d.ready) :
    0 ≤ SFLean.SkeletonB.Cstar (surgeryConstants d.choices.toRouteChoice)
      d.choices.epsilon d.choices.reconstruction ∧
    0 ≤ SFLean.SkeletonB.Ccross (surgeryConstants d.choices.toRouteChoice) := by
  have hr := hd.1.1.1.1.1
  have htheta := SFLean.Full.W.LNX018.route_theta_pos d.choices.toRouteChoice hr
  rcases hr with ⟨he, _, _, _, _, _, _, hch, _, hrec, _, _, _, _, hfin, _, _⟩
  have hrecpos : 0 < d.choices.reconstruction := by
    have hl := Real.log_pos (show (1 : ℝ) < 4 by norm_num)
    have hm := mul_nonneg hch he.le
    linarith
  have hden : 0 < 1-Real.exp (-2*min d.choices.epsilon d.choices.reconstruction) := by
    apply sub_pos.mpr
    apply Real.exp_lt_one_iff.mpr
    have hm := lt_min he hrecpos
    linarith
  constructor
  · change 0 ≤ (2/(1-Real.exp (-2*min d.choices.epsilon d.choices.reconstruction))) *
      d.choices.constants.Cfin (2*d.choices.reconstruction)
    exact mul_nonneg (div_nonneg (by norm_num) hden.le)
      (le_trans (by norm_num) (hfin _ (by positivity)))
  · change 0 ≤ 8*d.choices.constants.Cfin d.choices.constants.crossExponent /
      d.choices.constants.theta
    exact div_nonneg (mul_nonneg (by norm_num)
      (le_trans (by norm_num) (hfin _ (mul_nonneg htheta.le hch)))) htheta.le

theorem group_reciprocal (d : Context) (hd : d.ready) :
    1/(groupCount d.choices.toGroupChoice d.D : ℝ) ≤
      4*(247^3 : ℝ)*d.choices.M*d.choices.Ct*d.D ^ (-(1/4) : ℝ) := by
  have hs := d.standing hd
  have hD : 0 < d.D := by
    have hh := hs.2.2.2.2.1
    change 2 < d.D at hh
    linarith
  have hCt : 0 < d.choices.Ct := hd.1.1.1.1.2.2.2.2.2.2.1
  have hM : (0 : ℝ) < d.choices.M := by
    have hh := (group_bounds _ _ hd.1.1.1).1
    exact_mod_cast (show 0 < d.choices.M by omega)
  have hmN := hs.2.2.2.2.2.2.2.2.2.1
  have hm : 1 ≤ (groupCount d.choices.toGroupChoice d.D : ℝ) := by exact_mod_cast hmN
  have hmpos : (0 : ℝ) < groupCount d.choices.toGroupChoice d.D := by linarith
  have hq : 0 < d.D ^ (1/4 : ℝ) := Real.rpow_pos_of_pos hD _
  have hden : 0 < 2*(247^3 : ℝ)*d.choices.M*d.choices.Ct := by positivity
  have hfloor := Nat.lt_floor_add_one
    (d.D ^ (1/4 : ℝ)/(2*(247^3 : ℝ)*d.choices.M*d.choices.Ct))
  change d.D ^ (1/4 : ℝ)/(2*(247^3 : ℝ)*d.choices.M*d.choices.Ct) <
    (groupCount d.choices.toGroupChoice d.D : ℝ)+1 at hfloor
  have hx : d.D ^ (1/4 : ℝ) ≤
      (2*(groupCount d.choices.toGroupChoice d.D : ℝ))*
        (2*(247^3 : ℝ)*d.choices.M*d.choices.Ct) := by
    apply (div_le_iff₀ hden).mp
    linarith
  rw [Real.rpow_neg hD.le, div_le_iff₀ hmpos]
  have hmul := mul_le_mul_of_nonneg_right hx (inv_nonneg.mpr hq.le)
  rw [mul_inv_cancel₀ hq.ne'] at hmul
  nlinarith

/-- The exact comparison coefficient follows from the floor, including the factor four. -/
theorem comparison_bound (d : Context) (hd : d.ready) :
    SFLean.SkeletonB.Cstar (surgeryConstants d.choices.toRouteChoice)
        d.choices.epsilon d.choices.reconstruction /
        ((groupCount d.choices.toGroupChoice d.D : ℝ)*d.H) +
      (1-1/(groupCount d.choices.toGroupChoice d.D : ℝ))*
        SFLean.SkeletonB.Ccross (surgeryConstants d.choices.toRouteChoice)*
          ((comparison d).ηloc : ℝ)/d.H ≤
    comparisonConstant d.choices.toGroupChoice*d.D ^ (-(1/4) : ℝ)/(d.H : ℝ) := by
  obtain ⟨hA, hB⟩ := coefficients_nonnegative d hd
  have hrecip := group_reciprocal d hd
  have hη : 0 ≤ ((comparison d).ηloc : ℝ) := NNReal.coe_nonneg _
  have hm0 : 0 ≤ 1/(groupCount d.choices.toGroupChoice d.D : ℝ) := by positivity
  have hH : 0 < (d.H : ℝ) := by
    have hv := hd.2.2.2.2.1.2.2.2.1
    exact_mod_cast (show 0 < d.H by dsimp [Context.H]; omega)
  rw [div_mul_eq_div_div, ← add_div]
  apply (div_le_div_iff_of_pos_right hH).2
  have hmono := mul_le_mul_of_nonneg_left hrecip hA
  have hcross := mul_le_mul_of_nonneg_right (show
      1-1/(groupCount d.choices.toGroupChoice d.D : ℝ) ≤ 1 by linarith)
      (mul_nonneg hB hη)
  rw [comparison_eta d hd] at hcross
  unfold comparisonConstant
  rw [comparison_eta d hd]
  simp only [div_eq_mul_inv, one_mul] at hmono hcross ⊢
  nlinarith

end SFLean.Full.Contrib.CC01.Model
