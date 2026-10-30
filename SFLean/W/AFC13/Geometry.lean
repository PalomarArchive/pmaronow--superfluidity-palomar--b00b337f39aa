module

public import SFLean.W.AFC.Geometry

@[expose] public section

noncomputable section
open Set
open scoped BigOperators Topology
namespace SFLean.Full.W.AFC13
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab SFLean.Full.Contrib.AFC
open SFLean.Full.W.AFC

theorem clampTime_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (clampTime x).val = x := by
  simp [clampTime, max_eq_right hx.1, min_eq_right hx.2]

theorem pin_zero (y z : R3) (w : SinglePath) : pin y z w zeroTime = y := by
  simp [pin, zeroTime]

theorem pin_one (y z : R3) (w : SinglePath) : pin y z w oneTime = z := by
  simp [pin, oneTime]

theorem concatenate_pins (y u z : R3) (f g : SinglePath) (a : Time) :
    concatenate (pin y u f) (pin u z g) a =
      if a.val ≤ 1/2 then pin y u f (clampTime (2*a.val))
      else pin u z g (clampTime (2*a.val-1)) := by
  let : Fact ((0 : ℝ) ≤ 1/2) := ⟨by norm_num⟩
  let : Fact ((1/2 : ℝ) ≤ 1) := ⟨by norm_num⟩
  let l : C(Icc (0 : ℝ) (1/2), R3) :=
    ⟨fun b => pin y u f (clampTime (2*b.val)), by unfold clampTime pin; fun_prop⟩
  let r : C(Icc (1/2 : ℝ) 1, R3) :=
    ⟨fun b => pin u z g (clampTime (2*b.val-1)), by unfold clampTime pin; fun_prop⟩
  have h : l ⊤ = r ⊥ := by
    change pin y u f (clampTime (2*(1/2))) = pin u z g (clampTime (2*(1/2)-1))
    norm_num [clampTime]
    change pin y u f oneTime = pin u z g zeroTime
    rw [pin_one, pin_zero]
  change ContinuousMap.concat l r a = _
  split_ifs with ha
  · exact ContinuousMap.concat_left h ha
  · exact ContinuousMap.concat_right h (le_of_not_ge ha)

def leftSlope (y u : R3) (w : SinglePath) : R3 :=
  u-y-(w (clampTime (1/2))-w zeroTime)

def rightSlope (u z : R3) (w : SinglePath) : R3 :=
  z-u-(w oneTime-w (clampTime (1/2)))

def correction (y u z : R3) (w : SinglePath) (a : Time) : R3 :=
  y-w zeroTime + min (2*a.val) 1 • leftSlope y u w +
    max (2*a.val-1) 0 • rightSlope u z w

theorem twoPin_eq (y u z : R3) (w : SinglePath) (a : Time) :
    twoPin y u z w a = w a + correction y u z w a := by
  rw [twoPin, concatenate_pins]
  have hm0 : clampTime 0 = zeroTime := by apply Subtype.ext; norm_num [clampTime, zeroTime]
  have hm1 : clampTime 1 = oneTime := by apply Subtype.ext; norm_num [clampTime, oneTime]
  have hi0 (b c : ℝ) : intervalTime b c zeroTime = clampTime b := by
    simp [intervalTime, zeroTime]
  have hi1 (b c : ℝ) : intervalTime b c oneTime = clampTime c := by
    simp [intervalTime, oneTime]
  by_cases ha : a.val ≤ 1/2
  · rw [ite_eq_left ha]
    have hc : (clampTime (2*a.val)).val = 2*a.val :=
      clampTime_of_mem ⟨by linarith [a.property.1], by linarith⟩
    have hi : intervalTime 0 (1/2) (clampTime (2*a.val)) = a := by
      unfold intervalTime
      rw [hc]
      rw [show (1-2*a.val)*0+2*a.val*(1/2) = a.val by ring]
      exact clampTime_coe a
    simp only [pin, halfPair, increment, ContinuousMap.coe_mk, hi, hi0, hi1, hm0]
    dsimp [correction, leftSlope, rightSlope]
    rw [hc, min_eq_left (by linarith), max_eq_right (by linarith)]
    module
  · rw [ite_eq_right ha]
    have hc : (clampTime (2*a.val-1)).val = 2*a.val-1 :=
      clampTime_of_mem ⟨by linarith, by linarith [a.property.2]⟩
    have hi : intervalTime (1/2) 1 (clampTime (2*a.val-1)) = a := by
      unfold intervalTime
      rw [hc]
      rw [show (1-(2*a.val-1))*(1/2)+(2*a.val-1)*1 = a.val by ring]
      exact clampTime_coe a
    simp only [pin, halfPair, increment, ContinuousMap.coe_mk, hi, hi0, hi1, hm1]
    dsimp [correction, leftSlope, rightSlope]
    rw [hc, min_eq_right (by linarith), max_eq_left (by linarith)]
    module

theorem slope_bound (y u v : R3) (w : SinglePath) (L D : ℝ)
    (hy : ‖y-v‖ ≤ L) (hu : ‖u-v‖ ≤ L) (hw : pathDiameter w ≤ D) :
    ‖leftSlope y u w‖ ≤ 2*L+D := by
  have h := norm_sub_le_diameter w (clampTime (1/2)) zeroTime
  have h' : ‖u-y‖ ≤ 2*L := by
    calc
      _ = ‖(u-v)-(y-v)‖ := by congr 1; abel
      _ ≤ ‖u-v‖+‖y-v‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  exact (norm_sub_le _ _).trans (by linarith)

theorem rightSlope_bound (u z v : R3) (w : SinglePath) (L D : ℝ)
    (hu : ‖u-v‖ ≤ L) (hz : ‖z-v‖ ≤ L) (hw : pathDiameter w ≤ D) :
    ‖rightSlope u z w‖ ≤ 2*L+D := by
  have h := norm_sub_le_diameter w oneTime (clampTime (1/2))
  have h' : ‖z-u‖ ≤ 2*L := by
    calc
      _ = ‖(z-v)-(u-v)‖ := by congr 1; abel
      _ ≤ ‖z-v‖+‖u-v‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  exact (norm_sub_le _ _).trans (by linarith)

theorem hinge_sum (a : ℝ) : min (2*a) 1 + max (2*a-1) 0 = 2*a := by
  by_cases h : 2*a ≤ 1
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]; ring

theorem correction_bound (y u z : R3) (w : SinglePath) (B : ℝ)
    (hl : ‖leftSlope y u w‖ ≤ B) (hr : ‖rightSlope u z w‖ ≤ B)
    (a b : Time) :
    ‖correction y u z w a-correction y u z w b‖ ≤ 2*B*|a.val-b.val| := by
  suffices h : ∀ a b : Time, a.val ≤ b.val →
      ‖correction y u z w a-correction y u z w b‖ ≤ 2*B*(b.val-a.val) by
    rcases le_total a.val b.val with hab | hba
    · simpa [abs_of_nonpos (sub_nonpos.mpr hab)] using h a b hab
    · rw [norm_sub_rev, abs_of_nonneg (sub_nonneg.mpr hba)]
      exact h b a hba
  intro a b hab
  have hl' : min (2*a.val) 1 ≤ min (2*b.val) 1 := min_le_min_right _ (by linarith)
  have hr' : max (2*a.val-1) 0 ≤ max (2*b.val-1) 0 := max_le_max_right _ (by linarith)
  have he : correction y u z w a-correction y u z w b =
      (min (2*a.val) 1-min (2*b.val) 1) • leftSlope y u w +
      (max (2*a.val-1) 0-max (2*b.val-1) 0) • rightSlope u z w := by
    dsimp [correction]; module
  rw [he]
  calc
    _ ≤ ‖(min (2*a.val) 1-min (2*b.val) 1) • leftSlope y u w‖ +
        ‖(max (2*a.val-1) 0-max (2*b.val-1) 0) • rightSlope u z w‖ := norm_add_le _ _
    _ = (min (2*b.val) 1-min (2*a.val) 1)*‖leftSlope y u w‖ +
        (max (2*b.val-1) 0-max (2*a.val-1) 0)*‖rightSlope u z w‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hl'),
        abs_of_nonpos (sub_nonpos.mpr hr')]; ring
    _ ≤ (min (2*b.val) 1-min (2*a.val) 1)*B +
        (max (2*b.val-1) 0-max (2*a.val-1) 0)*B := by gcongr
    _ = ((min (2*b.val) 1+max (2*b.val-1) 0)-
        (min (2*a.val) 1+max (2*a.val-1) 0))*B := by ring
    _ = _ := by rw [hinge_sum, hinge_sum]; ring

end SFLean.Full.W.AFC13
