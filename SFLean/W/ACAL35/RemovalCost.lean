module

public import SFLean.W.ACAL35.Localization
public import SFLean.W.ACAL.Bump
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ACAL35
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Fix2.THM1

theorem removal_inside_nonneg (g : Geometry) (A : Finset Site) (x : Point) :
    0 ≤ (removalMasksV2 g A).inside x := by
  apply Finset.sum_nonneg
  intro v _
  apply Real.cos_nonneg_of_mem_Icc
  have h1 : 0 ≤ min (1 : ℝ)
      (max 0 (12*(‖fun c => coordinateDistance g x (sitePoint v) c‖-1/4))) :=
    le_min zero_le_one (le_max_left _ _)
  have h2 := min_le_left (1 : ℝ)
    (max 0 (12*(‖fun c => coordinateDistance g x (sitePoint v) c‖-1/4)))
  dsimp only [removalAngleV2]
  constructor <;> nlinarith [Real.pi_pos]

theorem removal_inside_zero_of_profile_ne_one (p : Parameters) (A : Finset Site)
    (phi : Point → ℝ) (Cphi : ℝ) (hprofile : ShortageProfileStatementV2 p A phi Cphi)
    (x : Point) (hx : phi x ≠ 1) : (removalMasksV2 p.geometry A).inside x = 0 := by
  obtain ⟨_, chi, _, _, _, _, hcentral, _⟩ := hprofile
  apply Finset.sum_eq_zero
  intro v hv
  by_contra hcos
  apply hx
  apply hcentral v hv x
  intro c
  by_contra hcoord
  have hnorm : 1/3 < ‖fun c => coordinateDistance p.geometry x (sitePoint v) c‖ := by
    have hh := norm_le_pi_norm (fun c => coordinateDistance p.geometry x (sitePoint v) c) c
    exact (lt_of_not_ge hcoord).trans_le ((le_abs_self _).trans hh)
  have hang : removalAngleV2 p.geometry v x = Real.pi/2 := by
    unfold removalAngleV2
    rw [max_eq_right (by linarith), min_eq_left (by linarith)]
    ring
  exact hcos (by rw [hang, Real.cos_pi_div_two])

theorem removal_cost_zero_of_inside_zero (g : Geometry) (A : Finset Site)
    (hm : masksValid g (centralRegion g A (1/2)) (removalMasksV2 g A))
    (x : Point) (hx : (removalMasksV2 g A).inside x = 0) :
    maskCost (removalMasksV2 g A) x = 0 := by
  let m := removalMasksV2 g A
  have hmin : IsLocalMin m.inside x := by
    apply Filter.Eventually.of_forall
    intro y
    change (removalMasksV2 g A).inside x ≤ _
    rw [hx]
    exact removal_inside_nonneg g A y
  have hnonneg (y : Point) : 0 ≤ m.outside y := Real.sqrt_nonneg _
  have hle (y : Point) : m.outside y ≤ 1 := by
    have hh := hm.2.2.2.1 y
    change m.inside y ^ 2 + m.outside y ^ 2 = 1 at hh
    nlinarith [sq_nonneg (m.inside y), hnonneg y]
  have hone : m.outside x = 1 := by
    have hh := hm.2.2.2.1 x
    rw [hx] at hh
    change (0 : ℝ)^2 + m.outside x ^ 2 = 1 at hh
    nlinarith [hnonneg x]
  have hmax : IsLocalMax m.outside x := by
    apply Filter.Eventually.of_forall
    intro y
    rw [hone]
    exact hle y
  change maskCost m x = 0
  simp [maskCost, hmin.fderiv_eq_zero, hmax.fderiv_eq_zero]

theorem RemovalCostStatement_of_deps
    (h : SFLean.Full.Contrib.ACAL.RemovalProfilesStatement) :
    SFLean.Full.Contrib.ACAL35.RemovalCostStatement := by
  obtain ⟨chi, C, _, hC, hprofiles⟩ := h SFLean.Full.W.ACAL.CentralBumpStatement_holds
  refine ⟨C, hC, ?_⟩
  intro p hp A phi Cphi hA hprofile x
  obtain ⟨hcanonical, _⟩ := hprofiles p hp.1 A hA
  obtain ⟨_, _, _, _, _, hcp, _, _, hm, _, hcost⟩ := hcanonical
  have hb : (removalMasksV2 p.geometry A).inside x ^ 2 +
      maskCost (removalMasksV2 p.geometry A) x ≤ C := by
    have hh := hcost x
    have hle := (hcp.2.1 x).2
    nlinarith
  by_cases hx : phi x = 1
  · simpa only [hx, mul_one] using hb
  · have hz := removal_inside_zero_of_profile_ne_one p A phi Cphi hprofile x hx
    rw [hz, removal_cost_zero_of_inside_zero p.geometry A hm x hz]
    have hphi := shortageProfile_forget_v2 p A phi Cphi hprofile
    nlinarith [hphi.2.1 x]

end SFLean.Full.W.ACAL35
